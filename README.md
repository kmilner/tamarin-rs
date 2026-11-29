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
  complete by its theorem and is used as it is. The theorem assumes that
  the rewrite table is a canonical presentation of the theory: the
  certifier establishes this for a table it accepts, and for any other
  table it is the theory author's premise (see [Convergence](#convergence)).
  Where that export gives up
  (for example, its fuel or work bound ran out, the equations are not
  AC-coherent, or an observation is a kind-level product), native asks the
  unproved generator behind it (unless a bound ran out) and then its own
  variant solvers, and uses a family from either only once the proved
  certificate checker has accepted it.
- **`proved-only`** answers every question that reaches the backend with
  proved code: it runs none of the Rust front ends the other two backends
  put before their engine. The constraint solver itself still settles many
  algebra questions in trusted Rust before it asks any backend, on
  proved-only as on the other two: the free part of a unification and the
  normal-form check (see [What is trusted](#what-is-trusted)). Its
  matches all go to the proved matcher. A unification that reaches the
  backend is answered with the family of the proved total unifier, or
  with the family native would list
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
listing misses a variant, the export gives up, and both Lean backends find a
trace the Maude run does not (`scripts/backend_gate/verdict_exceptions.tsv`).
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

- **On all three, the constraint solver's own algebra.** The solver
  answers these questions itself, before or instead of asking the backend.
  They are ported from the upstream prover, and on proved-only too they are
  Rust, not proved code. Answering them through Lean cost about 75 s more on
  a 110 s sample of the corpus.
  - Unification of term equations (`EquationStore::add_eqs_inner` in
    `tools/equation_store.rs`, reached from `solve_term_eqs_ac` in
    `constraint/solver/reduction.rs`, which first drops equations whose
    sides are the same term). The free unifier `unify_lnterm_factored`
    (`tamarin-term/src/unification.rs`) runs first. If it finds no unifier,
    the constraint system is contradictory. If it leaves no AC or C
    equation, its most general unifier is the answer. Otherwise only the
    remaining AC and C equations go to the backend, and Rust composes the
    reply with the free unifier. A request with a natural-number sum that
    the free unifier cannot sort goes to the backend whole. This is so on
    `maude` and `native` (`AlgebraBackend::may_settle_unification_in_rust`).
    On proved-only the free unifier only proposes: the handle answers the
    whole request with the proved total unifier's family, and the store
    keeps the free unifier and the handle's unifiers of the equations it
    leaves only where their compositions are that family or the unify check
    accepts them (`MaudeHandle::certified_unify_split`), and the proved
    family whole otherwise. What stays trusted there is the reading of that
    pair as its composition (`composeVFresh`, as the store reads it on every
    backend) and the dropping of equations whose sides are the same term.
  - On `maude` and `native` only, the normal-form check behind the
    "non-normal terms" contradiction (`has_non_normal_terms` and
    `SubstNfChecker` in `constraint/solver/contradictions.rs`, through
    `norm::nf_via_haskell_maude_with_sig`, `go_nf` in
    `tamarin-term/src/norm.rs`). It uses hand-written patterns for
    Diffie-Hellman, exclusive or and bilinear pairing, the free matcher for
    every rule whose left side has no AC or C operator, and the rule that
    two different AC operators at the root never match. Only the remaining
    AC and C matches go to the backend. A "not normal" verdict closes a
    branch. On proved-only (`AlgebraBackend::may_decide_normal_forms_in_rust`)
    every such verdict, a variable's included, is the proved normalizer's
    reply on the term compared with the term (`MaudeHandle::is_normal_form`):
    on a certified table the reply is the unique normal form, so the
    comparison decides; on any other table it is an irreducible reduct, so
    an equal reply proves the term normal and a different one refutes it on
    the premise that the equations are convergent. A refusal is an error,
    never "normal". What stays Rust there is which subterms are asked,
    Tamarin's definition, read from the signature's irreducible symbols, and
    `SubstNfChecker`'s rule that a term the substitution leaves unchanged is
    not created by it.
  - On `maude` and `native` only, matching without AC or C operators: in
    source refinement (`prepare_source_match` in
    `constraint/solver/sources.rs`, through `solve_match_lterm`), and of
    the guards of formulas against the system's actions
    (`try_match_all_guards` and `match_atom_via_maude` in
    `constraint/solver/simplify.rs`, through `structural_match`, and two
    ground guard terms compared as terms). Only a match that needs AC or C
    goes to the backend. Before source refinement asks for a match,
    `source_goal_may_match` (`sources.rs`) rejects a source whose head
    symbol under `KU` differs from the goal's. On proved-only
    (`AlgebraBackend::may_settle_matches_in_rust`) all of these send every
    match to the proved matcher and take its answer, and an error of the
    matcher fails the proof instead of reading as "no match". A source
    whose fact tag differs from the goal's is skipped on every backend:
    that is the shape of the constraint, not a match.
  - Equality of terms in canonical form (AC arguments flattened and
    sorted, C arguments sorted) read as equality modulo AC and C, wherever
    the solver compares terms. This covers the repeated-variable checks of
    the matchers above, the ground shortcut of `equal_subst_up_to_renaming`
    in `EquationStore::remove_permutations` (on `maude` and `native` only,
    `AlgebraBackend::may_settle_matches_in_rust`), the subterm store
    (`tools/subterm_store.rs`), the merging of nodes and facts with equal
    terms in `simplify.rs`, and the deduplication of goals, cases and
    formulas.
  - The rules built from variants. On maude and native the Diffie-Hellman
    and bilinear pairing intruder rules come from precomputed variant files
    (`intruder_variants.rs`, as upstream), and a rule without a reducible
    symbol is taken as its own only variant (`tools/rule_variants.rs`).
    Proved-only asks the backend for the variants of such a rule and fails
    unless they are the identity. It uses a precomputed file only once its
    rules match, up to renaming, the rules built from the variants that the
    proved export of Maude's listings gives; the check runs once per process
    (about 0.4 s for Diffie-Hellman, 0.7 s more for bilinear pairing). The
    building of intruder rules from variants, its filters
    (`intruder_rules.rs`) and the comparison of rules through the proved
    matcher are trusted Rust on every backend. On proved-only the
    minimisation of intruder rules does not reject a pair of rules because
    their terms cannot unify (a clash of head symbols); the backend's
    unifier answers that (`AlgebraBackend::may_settle_unification_in_rust`).
  - The constraint rules that encode the built-in equations, like every
    other constraint-solving rule. These include forbidden exponentiation
    and pairing, impossible chains, and the sort checks of `Fr` facts in
    `contradictions.rs`.

  `TAM_MAUDE_CACHE_STATS=1` counts these answers on a line of their own,
  `[ALGEBRA_PROVENANCE] solver (…)`, next to the backend's tallies, which
  see only what reaches the backend.
- **On `maude` and `native`, the backend's Rust front ends**
  (`crates/tamarin-term/src/maude_proc.rs`), which proved-only does not
  run:
  - the free unifier and its composition with the engine's answer
    (`factor_unification`, `free_composition`, `decode_unify_reply`);
  - the normal-form checks of `reduce`: a term without reducible symbols,
    or one `norm::nf_via_haskell` finds in normal form, is its own normal
    form (`reduce_by_symbol`, `reduce_by_structure`);
  - the matching front end (an empty request, rigid patterns compared as
    terms: `match_front_end`, `rigid_match_equal`);
  - the syntactic checks of `unifiable` and, on a module without AC or C
    operators, its answer from the free unifier;
  - `may_match` in `EquationStore::remove_permutations`
    (`AlgebraBackend::may_settle_matches_in_rust`).
- **On native**, the reading of the port's and the generator's replies as
  Maude replies, and the Maude backend's decoding and composition of them,
  as on `maude`.
- **On native and proved-only**, the encoders of the requests sent to the
  proved exports and the decoders of their replies
  (`crates/tamarin-term/src/lean_unification/whole/` and the term
  conversions of `maude_types.rs` they use). These include the rows of
  native's family sent to the unify check, which write each member as the
  prover reads it (the variables of its range fresh, apart from the
  request, whatever their names), and the reading of the family those rows
  stand for, and the reading of the proved listing of variants
  through the Maude backend's variant decoder. Also trusted: the
  composition of the tuple unpacker with the total unifier and matcher,
  and the C bridge and Lean runtime boundary of tamarin-algebra.
- **On all three**, the AC coherence warning outside the questions it asks
  the backend (the extension of each equation, the shortcut through a
  variable that absorbs the extra arguments, the comparison of normal
  forms), like the rest of the wellformedness report. It decides a
  warning, not a verdict.

So on proved-only, every algebra question that reaches the backend
(`MaudeHandle`) is answered by a contract export of tamarin-algebra, or
with a family that a contract export has certified. Each answer is read
through the trusted encoders and decoders above. A table the certifier did
not accept adds the premise that the equations are convergent (see
[Convergence](#convergence)). The questions the solver settles itself are
answered by the trusted Rust of the first item, on proved-only as on the
other two backends, except its normal forms.

Code that only proposes is not trusted. This covers native's own variant
solvers, the unproved generator of Maude's listings, the factoring that
lists native's family of unifiers for the unify check on proved-only, and
the names proposed for the witnesses of a unifier
(`unifier_presentation.rs`). Their output is used only once a proved check
has accepted it. The ranks of Maude's term order (`maude_ranks.rs`) and the
module's equations in the order of its text steer only the order and the
names of a family, whose correctness theorem holds for any of them.

Whether the Lean proofs were checked is a property of the build. Building
tamarin-algebra elaborates its proof root and runs its export audit before
it links the runtime, unless `TAMARIN_ALGEBRA_SKIP_PROOFS` is set. A build
with the Lean backends says which tamarin-algebra source it compiled, and
whether that is the pinned revision, on the last line of `--version`, for
example
`tamarin-algebra git:d76ec45… (the pinned revision), proofs checked`. A run
on native or proved-only prints the same line on stderr; `--quiet` drops it
unless it reads `PROOFS NOT CHECKED` or names a source other than the
pinned revision. Standard output does not change. The backend gate refuses
a binary whose line does not end in `proofs checked`.

A change of the Lean toolchain (`lean/lean-toolchain` in tamarin-algebra)
or of the pinned revision is reviewed by reading the diff of the three
manifests (`ExportManifest.txt`, `SpecManifest.txt`,
`BehaviourManifest.txt`) between the two revisions, since they state what
the proofs cover. Nothing checks that review automatically.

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
