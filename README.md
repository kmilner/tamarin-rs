# tamarin-prover (Rust port)

A Rust port of the [Tamarin Prover](https://tamarin-prover.com/), a tool
for analysing security protocols. It aims to reproduce the Haskell prover's
output exactly, with faster proof search and lower memory use.

The port supports batch proving and the interactive web GUI, including SAPIC
and accountability. Observational equivalence (`--diff`) and ProVerif / DeepSec
exports are not yet implemented.

**Always reverify generated proofs with the Haskell tamarin-prover.** This port was
translated with extensive LLM assistance; don't rely on its results alone.
That said, for many theories it is still faster to prove using tamarin-rs and
verify the result with tamarin-prover than it is to prove directly in
tamarin-prover.

## Quick start

Build prerequisites: Rust 1.96 or later, Node.js (22.12+ or 24+), npm, Git, Bash, and Make.
You will also need Maude to run the prover and Graphviz for server-rendered graphs,
see the [Tamarin manual installation instructions](https://tamarin-prover.com/manual/master/book/002_installation.html).


```bash
make install
tamarin-rs --prove theory.spthy
tamarin-rs interactive /path/to/theories
```

`make install` installs a release build to `~/.local/bin/tamarin-rs` by default, you may
have to add it to your PATH if it is not already (or just use the full path directly).

See the [build and development guide](docs/DEVELOPMENT.md) for custom install
paths, frontend development, and the Haskell test build.

## Lean certificates

Generate a Lean module from any directory with `tamarin-rs` and Maude on
`PATH`. Generation runs entirely in the Rust prover. Verification needs the
TamarinDyLean Lean checker and its Lean dependencies. A `tamarin-rs` release
and the checker revision released with it must be used together. Check a
module only with the checker revision released together with the
`tamarin-rs` that generated it, upgrade both together, and regenerate
modules after an upgrade. See `docs/certifying-a-theory.md` in the checker's
source tree for setup.

From the checker's configured `tamarindylean/` directory, try

```bash
tamarin-rs --cert DHExp.lean tests/certify/DHExp.spthy &&
  lake env lean DHExp.lean
```

`--cert FILE` implies `--prove` and accepts one theory. Repeat `--prove=NAME`
to select exact lemma names. The exporter includes their source and reuse
dependencies. Use the same options as for ordinary proving, including
`--auto-sources` where required. Pass definitions separately (`-D=A -D=B`).
The Lean DSL cannot represent an individual flag containing whitespace,
commas or control characters.

With `--cert`, Rust prints well-formedness warnings to standard error before
proof search. They are nonfatal by default. Add `--quit-on-warning` to stop
before search and leave the certificate destination untouched.

Rust searches once. It extracts concrete executions from solved systems
and replays completed proof trees to record derivations. Claims can also
have direct Lean proofs, for example if no active rule emits an action
required by a guard. The diagnostics identify independent arguments and
vacuous results. Check the preprocessor settings in particular for these.

**An export is a candidate.** A failed export still prints the verdicts,
but it exits non-zero and leaves the destination untouched, so keep the
`&&`. Before running an unfamiliar module, inspect its source. Lean files can execute code. Require successful elaboration of
the entire file and inspect the theorem statements and `#print axioms`
reports. Verification uses the project's semantics and checker, including
compiled evaluation for `native_decide`. Compare the embedded theory,
included files, flags and exact claims with the intended input.

* `.certified` proves a universal claim or supplies an existential witness.
* `.attack` refutes a universal claim. `.noTrace` refutes an existential.
* `.annotated` concerns a normal graph with internal knowledge annotations.
  For accountability models, inspect the translated rules and trace
  obligations. They do not establish accountability or its RP condition.

After a successful export, standard error lists the declaration written for
each lemma, with a note on what annotated and accountability claims state.
The module's first comment names the `tamarin-rs` revision that wrote it
and the certificate format version of its proof records.
[The layout of a generated module](docs/certificate-lean-module.md)
describes its parts for an audit.

Unsupported steps or deductions can prevent export or verification.

**Action-origin evidence can fail in Lean after a successful export.** For
a falsified exists-trace lemma in a theory with natural numbers, the
exporter proposes an action-origin proof (`.noTrace` by the tactic
`certify_origin_no_trace`) whenever the lemma has a supported shape: one
action at an existential time point, or two actions on the same message.
The tactic closes only two cases: the lemma names a public constant other
than the one the rule emits, or a natural-number order restriction is
contradictory. In any other case, for example a lemma asking for
`Seen('a')` where the only rule emits `Seen(~x)` with `~x` fresh, the
export exits with status 0 but Lean rejects the module. Nothing false is
accepted; the lemma is simply not certified. For this kind of evidence the
exit status does not guarantee that Lean accepts the module: the Lean
check is the verdict. Extending the tactic is planned.

Diff mode, SAPIC, XOR and user-defined AC operators are outside the scope
of certification. For raw proof records, use
[`--cert-dir DIR`](docs/certificate-format.md) separately.

## batch-tamarin

Set a [batch-tamarin](https://github.com/tamarin-prover/batch-tamarin) recipe's
`tamarin_versions.<alias>.path` to `tamarin-rs` or its full path. Its generated
`+RTS -N<cores> -RTS` arguments work automatically, setting the worker count
just like `--processors=<cores>`. The `-M<size>` RTS option is also accepted
as an alias for `--memory-limit` (see below); other RTS options are rejected.
batch-tamarin handles memory limits and timeouts itself. Tested with
batch-tamarin 1.2.0.

## Memory limits

For batch runs on Linux and macOS, `--memory-limit=<size>` (or `+RTS -M<size> -RTS`)
sets a threshold for the combined memory of the prover and its Maude helpers:
RSS on Linux, physical footprint on macOS. For example, `--memory-limit=4GiB`.
The job stops when sampled usage
exceeds the threshold. Usage can overshoot between samples; unfinished
proofs are lost. See [memory-limit behavior and limitations](docs/PERFORMANCE.md#memory-limits).

## Checking proofs

With the Haskell `tamarin-prover` installed, this helper proves a theory with
Rust and rechecks the result with Haskell:

```bash
./prove_and_reverify.sh theory.spthy > proof.spthy
```

Use the pinned Haskell build for replay. Tamarin 1.12.0 cannot replay some
proofs produced by this port. See the [compatibility notes](docs/STATUS.md#proof-reverification).

## Status and performance

- **Compatibility:** parity gates cover the proof and web corpora,
  with stored-proof replay checked by focused regressions. See
  [coverage and remaining differences](docs/STATUS.md).
- **Performance:** The eight-theory x86_64 Linux benchmark measured a
  3.3–71× speedup (median 17×) over the pinned upstream Tamarin build at 1, 4,
  and 16 cores. On one core, Rust used 45–94% less peak memory, with a median
  reduction of 88%. See [results and methodology](docs/PERFORMANCE.md).
- **Development:** `make check` runs formatting and Clippy; `make test` runs
  the Rust tests. See [TESTING.md](TESTING.md) for parity and browser tests,
  and the [script reference](scripts/README.md) for individual tools.

## License

All contributions are considered MIT-licensed by default. However, code derived
from Tamarin is GPL 3.0 and the upstream submodule and patches
are also GPL 3.0. As such, **the built binary is GPL 3.0.** See the
[licensing notes](docs/LICENSING.md) for details.
