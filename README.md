# tamarin-prover (Rust port)

A Rust port of the [Tamarin Prover](https://tamarin-prover.github.io/), a tool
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

Build prerequisites: Rust, Node.js (22.12+ or 24+), npm, Git, Bash, and Make.
The default build uses Maude. The experimental native and proved-only backends run
theories without a Maude executable. See the [backend coverage table](https://github.com/kmilner/tamarin-algebra/blob/main/lean/README.md#coverage-and-remaining-work)
and [Algebra backends](#algebra-backends) below.
Server-rendered graphs require Graphviz. See the [Tamarin installation instructions](https://tamarin-prover.com/manual/master/book/002_installation.html).


```bash
make install
tamarin-rs --prove theory.spthy
tamarin-rs interactive /path/to/theories
```

`make install` installs a release build to `~/.local/bin/tamarin-rs` by default, you may
have to add it to your PATH if it is not already (or just use the full path directly).

See the [build and development guide](docs/DEVELOPMENT.md) for custom install
paths, frontend development, and the Haskell test build.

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

## Algebra backends

Tamarin asks an algebra engine four kinds of questions: unification,
matching, normalization and variants. `--algebra-backend` chooses who
answers them. `maude` is the default and works in every build; `native` and
`proved-only` need a build with `--features lean-unification`, which links
the [tamarin-algebra](https://github.com/kmilner/tamarin-algebra) Lean
library into the binary. Neither of them starts Maude. All three work in
batch mode, in `interactive` mode and in `variants` mode; the `test`
self-test needs Maude.

```bash
cargo build --release --features lean-unification
tamarin-rs --algebra-backend=native --prove theory.spthy
tamarin-rs interactive --algebra-backend=proved-only /path/to/theories
```

- **`maude`** answers in Rust the parts of a question that need no algebra
  engine (the free part of a unification, the normal-form checks, rigid
  matches) and sends everything else to a Maude subprocess.
- **`native`** runs the same Rust code as `maude` and sends each request
  that `maude` would send to Maude to a proved Lean export instead. The
  delayed AC and C equations of a unification go to a proved port of
  Maude's unification algorithm, run under Maude's term order on the
  theory's module, so the unifiers are Maude's, in Maude's order; where the
  port gives up, the proved total unifier answers. Matches and normal forms
  come from the proved matcher and normalizer. A variants query goes to a
  proved generator of Maude's `get variants` listing, whose family is
  complete by its theorem and is used as it is. Where that export gives up
  (for example, its fuel or work bound ran out, the equations are not
  AC-coherent, or an observation is a kind-level product), native asks the unproved generator behind it (unless the bound ran out)
  and then its own variant solvers, and uses a family from either only once
  the proved certificate checker has accepted it.
- **`proved-only`** answers every question with proved code. It runs none
  of the Rust shortcuts of the other two. A unification is answered with the
  family of the proved total unifier, or with the family native would list
  where a further proved export, `tamarin_theory_unify_check`, certifies
  that family a complete set of unifiers of the request; matching,
  normalization and the existence of a unifier have proved exports of their
  own. Variants go first to the same proved generator of Maude's listings;
  on a table the certifier below did not accept, its family is used only
  once the certificate checker has accepted it. Where the export gives up
  or is not asked (a rewrite table with a name constant), proved-only's own
  variant solvers propose a family and the checker decides it; the unproved
  generator is never asked. `TAM_RS_NATIVE_REFERENCE=unify` turns off the
  certified use of native's unifiers.

On the 451 theories of the regression corpus (November 2026) native and
proved-only print what the Maude backend prints on all but one,
`native_ac_marker_trace`, whose equation is not AC-coherent. There Maude's
listing misses a variant, the checker refuses it, and both Lean backends
find a trace the Maude run does not (`scripts/backend_gate/verdict_exceptions.tsv`).
Native is faster than proved-only on theories with many unification
queries.

### Convergence

Tamarin requires a theory's equations to be convergent and takes the
author's word for it. The Lean backends check instead: a proved certifier
examines the theory's rewrite table. It accepts the tables of the built-in
theories; a table with user equations it may or may not accept. Answers
over an accepted table rest on no assumption about the equations. When it
does not accept the table, the run goes ahead on the author's word, as
every Maude run does, and says so once per theory on stderr:

```
[Theory T] note: the equational theory's convergence was not certified by the proved checker; results assume the user-specified equations are convergent, as Maude-based Tamarin also assumes
```

The Maude backend, which has no certifier, never prints the line, and
`--quiet` drops it. Standard output is the same with and without it.

On such a table, a variant query that the export of Maude's listings and
the specialised solvers do not answer goes to a folding search that relies
on the author's word that the equations also have the finite variant
property. Without that property no complete set of variants exists and the
search would not end, so native and proved-only bound it (65536 narrowing
sites, `TAM_RS_NATIVE_VARIANTS_WORK`; the export first gives up after 1024
narrowing layers, `TAM_RS_MAUDE_VARIANTS_FUEL`). The run then fails with an
error that names the term and says that variant computation did not finish,
after printing on stderr the theory's Subterm Convergence and AC Coherence
warnings in the words of the wellformedness report. No incomplete set of
variants is used and nothing is written to standard output. On such a
theory Maude's variant computation does not return.

### The AC coherence warning

The wellformedness report's "AC Coherence Warning" (upstream PR 992,
carried in [`patches/`](patches/README.md)) names each equation that
rewrites at an AC operator but does not apply when that operator has
further arguments. As in Tamarin, the check asks the algebra backend: for
each equation with an AC operator at the root of its left-hand side, it
matches the extended left-hand side against every rule and normalizes the
results. On native and proved-only the Lean matcher and normalizer answer;
on an uncertified table the normalizer's answer is the normal form only on
the premise that the equations are convergent. All three backends print the
same warning.

### Parallel proof search

`--processors` works on all three backends and prints the same proofs for
every worker count. Native and proved-only share one in-process session
among their workers instead of a pool of Maude processes (see
[parallel proof search](docs/PERFORMANCE.md#parallel-proof-search)).

### What is trusted

On `maude`, Maude and all of the Rust code are trusted. On `native` and
`proved-only` the Lean exports are proved, and this Rust code is trusted,
not proved:

- **The Rust shortcuts that `native` shares with `maude`** (none of them
  runs on proved-only):
  the free unifier and its composition with the engine's answer
  (`factor_unification`, `free_composition`, `decode_unify_reply` in
  `maude_proc.rs`), the normal-form checks of `reduce` (a term without
  reducible symbols, `norm::nf_via_haskell`), the matching front end (an
  empty request, rigid patterns compared as terms: `match_front_end`,
  `rigid_match_equal`), the syntactic checks of `unifiable`, and `may_match`
  in `EquationStore::remove_permutations`
  (`AlgebraBackend::may_settle_matches_in_rust`).
- **On native**, the reading of the port's and the generator's replies as
  Maude replies, and the Maude backend's decoding and composition of them,
  as on `maude`.
- **On native and proved-only**, the encoders of the requests sent to the
  proved exports and the decoders of their replies
  (`crates/tamarin-term/src/lean_unification/whole/` and the term
  conversions of `maude_types.rs` they use, including the rows of
  native's family sent to the unify check and the reading of the family
  those rows stand for, and the reading of the proved listing of variants
  through the Maude backend's variant decoder), the composition of the
  tuple unpacker with the total unifier and matcher, and the C bridge and
  Lean runtime boundary of tamarin-algebra.
- **On all three**, the AC coherence warning outside the questions it asks
  the backend (the extension of each equation, the shortcut through a
  variable that absorbs the extra arguments, the comparison of normal
  forms), like the rest of the wellformedness report. It decides a
  warning, not a verdict.

Code that only proposes is not trusted: native's own variant solvers, the
unproved generator of Maude's listings, the factoring that lists native's
family of unifiers for the unify check on proved-only, and the names
proposed for the witnesses of a unifier (`unifier_presentation.rs`). Their
output is used only once a proved check has accepted it. The ranks of
Maude's term order (`maude_ranks.rs`) and the module's equations in the
order of its text steer only the order and the names of a family, whose
correctness theorem holds for any of them.

[TESTING.md](TESTING.md#algebra-backends) describes the bounds, the
diagnostics, the tests and the regression gate that compares the backends.

## Checking proofs

With the Haskell `tamarin-prover` installed, this helper proves a theory with
Rust and rechecks the result with Haskell:

```bash
./prove_and_reverify.sh theory.spthy > proof.spthy
```

Some theories need a patched Haskell build for proof replay; see
[compatibility notes](docs/STATUS.md#proof-reverification).

## Status and performance

- **Compatibility:** byte-identical batch output on a 432-file parity corpus,
  with stored-proof replay checked in both directions. See
  [coverage and remaining differences](docs/STATUS.md).
- **Performance:** The eight-theory x86_64 Linux benchmark measured a
  6.1–141× speedup over Tamarin 1.12.0 (median 35×) at 1, 4, and 16 cores. On one core,
  Rust used 58–96% less peak memory, with a median reduction of 93%. See
  [results and methodology](docs/PERFORMANCE.md).
- **Development:** `make check` runs formatting and Clippy; `make test` runs
  the Rust tests. See [TESTING.md](TESTING.md) for parity and browser tests,
  and the [script reference](scripts/README.md) for individual tools.

## License

All contributions are considered MIT-licensed by default. However, code derived
from Tamarin is GPL 3.0 and the upstream submodule and patches
are also GPL 3.0. As such, **the built binary is GPL 3.0.** See the
[licensing notes](docs/LICENSING.md) for details.
