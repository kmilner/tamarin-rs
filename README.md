# tamarin-prover (Rust port)

<img align="right" src="crates/tamarin-server/assets/img/tamarin-rs-logo-vector.svg" width="72" height="72" alt="">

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

Use `--cert FILE` to prove a theory and write a certificate for
[tamarin-lean](https://github.com/cascremers/tamarin-lean). To check it,
install [elan](https://github.com/leanprover/elan) and run these commands
from the repository root.

```bash
./setup.sh lean  # fetch and build the matching checker once
tamarin-rs --cert DHExp.lean crates/tamarin-prover/tests/fixtures/certify/DHExp.spthy &&
  scripts/lean_checker.sh check DHExp.lean
```

Lean files can execute code. Use `scripts/lean_checker.sh check` for
certificates you receive from others. It checks each command before Lean
elaborates it, then [audits the compiled theorems](docs/certificate-lean-module.md#8-what-the-checker-accepts).
A successful check lists the verdicts it found.

```
Lean accepted …/DHExp.lean (2 verdicts on theory DHExp audited)
  exponent_secret: certified (trace-level)
  gen_unique: certified (trace-level)
```

The verdicts apply to the embedded theory. Compare it with your input and
check that the report covers the [claims you intended to verify](docs/certificate-lean-module.md#7-the-public-declarations).

Certification excludes SAPIC, diff mode, XOR and user-defined AC operators.
The [proof record format](docs/certificate-format.md) describes the evidence in the module.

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
