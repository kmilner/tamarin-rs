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
The default build also compiles the proved Lean algebra library, which needs
x86_64 GNU/Linux, [elan](https://github.com/leanprover/elan) (for `lake`), a C
compiler and GNU binutils; its first build takes about five minutes (see
[Building](docs/DEVELOPMENT.md#building)). A default build runs the prover on
the `native` algebra backend, which needs no Maude executable;
`--algebra-backend=maude` runs it on Maude as the Haskell prover does. On
other platforms, or without a Lean toolchain, build the Maude-only binary with
`--no-default-features` (`make install CARGO_FLAGS=--no-default-features`).
See the [backend coverage table](https://github.com/kmilner/tamarin-algebra/blob/main/lean/README.md#coverage-and-remaining-work)
and [Algebra backends](#algebra-backends) below.
You will also need Graphviz for server-rendered graphs,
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
answers them. `maude` works in every build; `native` and `proved-only` need
the Cargo feature `lean-unification`, which links the
[tamarin-algebra](https://github.com/kmilner/tamarin-algebra) Lean library
into the binary. The feature is on by default (building it needs a Lean
toolchain, see [Building](docs/DEVELOPMENT.md#building));
`--no-default-features` builds the Maude-only binary. Neither of them starts
Maude, so `--with-maude` and `--maude-processes` do not apply to them and a
machine without Maude runs them. Without `--algebra-backend`, a default
build runs on `native` and a build without the feature on `maude`. All
three work in batch mode, in `interactive` mode and in `variants` mode; the
`test` self-test checks the Maude installation and runs on `maude` unless a
backend is named.

```bash
cargo build --release
tamarin-rs --prove theory.spthy                      # native
tamarin-rs --algebra-backend=maude --prove theory.spthy
tamarin-rs interactive --algebra-backend=proved-only /path/to/theories
cargo build --release --no-default-features          # Maude only
```

On native and proved-only the comment block of the output says
`Maude version not used (native)` (or `proved-only`) where the Maude
backend names Maude's version, and standard error starts with a line
naming the build of the Lean library (not on `--parse-only`, which asks it
nothing).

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
  AC-coherent, or an observation is a kind-level product), the run stops
  with an error (below): no other route lists a family of variants.
- **`proved-only`** answers every question that reaches the backend with
  proved code: it runs none of the Rust front ends the other two backends
  put before their engine, and the constraint solver sends it every
  unification (the equation store's included), every normal-form verdict
  and every match, where the other two settle many of them in Rust first.
  What Rust still decides on proved-only (the composition of a proved
  answer, shape tests, equality of terms in canonical form, the rules
  built from variants, the variants a theory supplies itself) is listed
  under [What is trusted](#what-is-trusted). A unification is answered
  with the family of the proved total unifier, or
  with the family native would list
  where a further proved export, `tamarin_theory_unify_check`, certifies
  that family a complete set of unifiers of the request; matching,
  normalization and the existence of a unifier have proved exports of their
  own. Variants go first to the same proved generator of Maude's listings;
  on a table the certifier below did not accept, its family is used only
  once the certificate checker has accepted it. Where the export gives up
  or the checker refuses its family, the run stops with an error.
  `TAM_RS_NATIVE_REFERENCE=unify` turns off the certified use of native's
  unifiers.

On the 451 theories of the regression corpus (November 2026) native and
proved-only print what the Maude backend prints on all but one,
`native_ac_marker_trace`, whose equation is not AC-coherent. There Maude's
listing misses a variant, the export gives up, and both Lean backends stop
with the error below (`scripts/backend_gate/pending.tsv`).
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

On the example corpus the certifier accepts every table but those of the 13
csf26-ac models with `unionUD(add(x, y)) = x`. With `add` AC, that equation
gives `unionUD(a + b)` the two normal forms `a` and `b`, so the equations are
not convergent and no certifier can accept them.

A variant query that the proved export of Maude's listings does not answer
stops the run on native and proved-only, with an error that names the term
and the backend, says why the export did not answer (for instance that the
equations are not AC-coherent), and points at `--algebra-backend=maude`. Without
the finite variant property no complete set of variants exists, so the
export gives up (after 1024 narrowing layers, `TAM_RS_MAUDE_VARIANTS_FUEL`)
and the run stops in that way, after printing on stderr the theory's Subterm
Convergence and AC Coherence warnings in the words of the wellformedness
report. No incomplete set of variants is used and nothing is written to
standard output. On such a theory Maude's variant computation does not
return.

### Name constants in equations

An equation may mention a fresh name constant, as in `f(x, ~'c') = x`
(public names are rejected by the parser, as in Tamarin). Native and
proved-only number the name constants of the equations once, by first
occurrence in the equations, and give each the same constant in the
rewrite table, in the module's equations and in every variants query, so
that `~'c'` is one atom wherever it occurs and two names are never one
atom; a variant that binds a variable to `~'c'` (the variants of
`f(y, z)` include `z = ~'c'`) reads back as that name. The fixture
`crates/tamarin-prover/tests/fixtures/native_named_equation.spthy` proves
and falsifies lemmas that depend on this. The Maude backend numbers the
constants of each equation of its module, and of each query, on their own,
as Haskell Tamarin does, so on such a theory it can read a name of a query
as another name of the equations, or stop on a constant it does not know
(`mterm_to_lnterm: unknown constant`); use native or proved-only there.
The numbering is part of the trusted Rust encoding of requests; the export's
theorem holds for any numbering in which one name is one atom. Which order
the listing has is not proved to be Maude's here, as nowhere: as a check, a
Maude backend changed to number the names in the same way (an experiment,
not in the code) listed the same variants in the same order for every
query of the fixture (8 queries) and of a theory with three such equations,
Diffie-Hellman and exclusive-or (16 queries), and printed the same proofs as
native and proved-only.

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

- **The constraint solver's own algebra.** The solver asks algebra
  questions of its own: it unifies term equations, decides whether terms
  are in normal form, and matches terms. On `maude` and `native` it answers
  many of them in Rust, ported from the upstream prover, before or instead
  of asking the backend. On `proved-only` it sends every unification
  (the equation store's included), every normal-form verdict and every
  match of terms to the proved exports; what Rust still decides there is
  named in each item below.
  - Unification of term equations (`EquationStore::add_eqs_inner` in
    `tools/equation_store.rs`, reached from `solve_term_eqs_ac` in
    `constraint/solver/reduction.rs`, which first drops equations whose
    sides are the same term). On `maude` and `native`
    (`AlgebraBackend::may_settle_unification_in_rust`) the free unifier
    `unify_lnterm_factored` (`tamarin-term/src/unification.rs`) runs
    first. If it finds no unifier, the constraint system is
    contradictory. If it leaves no AC or C equation, its most general
    unifier is the answer. Otherwise only the remaining AC and C equations
    go to the backend, and Rust composes the reply with the free unifier.
    A request with a natural-number sum that the free unifier cannot sort
    goes to the backend whole. On proved-only the free unifier only
    proposes: the handle answers the whole request with the proved total
    unifier's family, and the store keeps the free unifier and unifiers
    of the equations it leaves (the family native lists for them, else the
    handle's answer to them) only where their compositions are that family
    or the unify check accepts them
    (`AlgebraSession::certified_unify_split`), and the proved family whole
    otherwise, also where the proposal fails or the request has such a
    natural-number sum. What stays trusted there is the reading of that
    pair as its composition (`composeVFresh`, as the store reads it on
    every backend) and the dropping of equations whose sides are the same
    term. `applyBound`'s lift of system variables in
    `EquationStore::apply_eq_store`, which on `maude` and `native` reads a
    range variable spelled like an unbound variable of the request as that
    variable, has nothing to lift on a family that is sound when its range
    is read as fresh (the two sides of its request share no variable, and
    AC and C are regular); on proved-only a variable to lift is an error.
  - The normal-form check behind the "non-normal terms" contradiction
    (`has_non_normal_terms` in `constraint/solver/contradictions.rs`) and
    behind the filter of variant substitutions that create non-normal terms
    (`SubstNfChecker`). On `maude` and `native` it is
    `norm::nf_via_haskell_maude_with_sig` (`go_nf` in
    `tamarin-term/src/norm.rs`): hand-written patterns for Diffie-Hellman,
    exclusive or and bilinear pairing, the free matcher for every rule
    whose left side has no AC or C operator, and the rule that two
    different AC operators at the root never match; only the remaining AC
    and C matches go to the backend. The contradiction check takes a
    variable or a constant as normal without asking, and on a signature
    without reducible symbols neither check runs. A "not normal" verdict
    closes a branch. On proved-only
    (`AlgebraBackend::may_decide_normal_forms_in_rust`) every verdict of
    either check, for a variable, a constant or a signature without
    reducible symbols too, is the proved normalizer's reply on the term
    compared with the term (`AlgebraSession::is_normal_form`): on a certified
    table the reply is the unique normal form, so the comparison decides;
    on any other table it is an irreducible reduct, so an equal reply
    proves the term normal and a different one refutes it, since a
    reduction from an irreducible term only rearranges it modulo AC and C;
    neither verdict needs the premise that the equations are convergent.
    A refusal is an error, never
    "normal". What stays Rust there is which subterms are asked, Tamarin's
    definition, read from the signature's irreducible symbols, and
    `SubstNfChecker`'s rule that a term the substitution leaves unchanged
    is not created by it.
  - Matching in source refinement (`prepare_source_match` in
    `constraint/solver/sources.rs`, through `solve_match_lterm`), and of
    the guards of formulas against the system's actions
    (`try_match_all_guards` and `match_atom_via_maude` in
    `constraint/solver/simplify.rs`, two ground guard terms compared as
    terms). On `maude` and `native`
    (`AlgebraBackend::may_settle_matches_in_rust`) a match without AC or C
    operators is computed in Rust (`structural_match`), only a match that
    needs AC or C goes to the backend, and `source_goal_may_match`
    (`sources.rs`) rejects a source whose head symbol under `KU` differs
    from the goal's. On proved-only every match of terms goes to the
    proved matcher and its answer is taken, and an error of the matcher
    fails the proof instead of reading as "no match".
  - Shape tests that ask nothing of the algebra, on every backend: two
    facts with different tags or numbers of terms, or two rule instances
    with different rules or numbers of premises or conclusions, do not
    unify or match, and a fact without terms needs no unifier or matcher
    (`unify_ln_fact_eqs`, `unifiable_ln_facts` and
    `unifiable_rule_ac_insts` in `rule.rs`, and the fact test of
    `prepare_source_match`). The timepoint of an action guard is a node
    variable: `match_atom_via_maude` binds it, or compares it with the
    action's node by name and index.
  - Equality of terms in canonical form (AC arguments flattened and
    sorted, C arguments sorted) read as equality modulo AC and C, wherever
    the solver compares terms. This covers the repeated-variable checks of
    the matchers above, the joining of the matchers of several guards
    (`combine_substs`), the ground shortcut of `equal_subst_up_to_renaming`
    in `EquationStore::remove_permutations` (on `maude` and `native` only,
    `AlgebraBackend::may_settle_matches_in_rust`), the subterm store
    (`tools/subterm_store.rs`), the merging of nodes and facts with equal
    terms in `simplify.rs`, and the deduplication of goals, cases and
    formulas.
  - The rules built from variants. On `maude` and `native` the
    Diffie-Hellman and bilinear pairing intruder rules come from
    precomputed variant files (`intruder_variants.rs`, as upstream), and a
    rule without a reducible symbol is taken as its own only variant
    (`tools/rule_variants.rs`). Proved-only asks the backend for the
    variants of such a rule and fails unless they are the identity. It
    uses a precomputed file only once `certify_intruder_variant_rules`
    accepted it: in a proved-only session of its own on the
    file's own signature (builtin Diffie-Hellman, or bilinear pairing),
    every answer of which must come from a proved export alone, the
    variants of the destructor rules are computed (`exp` and `inv`, `pmult`
    and `em`) and the intruder rules built from them; every rule of the
    file must be one of the built rules up to renaming, and every built
    rule must be a rule of the file up to renaming, be made redundant by
    one, or be a double-premise rule. The shipped files are certified so
    once per build, not per run: the test
    `the_precomputed_intruder_rules_are_certified_by_the_proved_variants`
    (`crates/tamarin-prover/tests/native_backend.rs`) certifies the two
    embedded files read with their own signatures and checks that their
    texts have the SHA-256 digests the binary records
    (`CERTIFIED_DH_SHA256`, `CERTIFIED_BP_SHA256` in
    `intruder_variants.rs`). A run takes a file on that certificate when
    the compiler's digest of the embedded text is the recorded one, the
    theory's signature reads the file as the file's own signature does,
    and the linked tamarin-algebra is exactly the pinned revision the test
    ran on (`--version` says `(the pinned revision)`); it certifies the
    file at run time, once per process (about 0.4 s for Diffie-Hellman,
    0.7 s more for bilinear pairing), only when the theory's signature
    reads it differently (a theory that declares a symbol `mult`, or `em`
    with bilinear pairing, of its own: that reading is refused), the
    embedded text is not the certified one, or the library is another
    build (`-dirty`, `+toolchain:`, `+lake:`, another commit).
    `TAM_DBG_VARIANTS=1` or `TAM_MAUDE_CACHE_STATS=1` says on stderr which
    it did. The certificate is the proved export's run in that test, not
    data a proof checked: the variants are proved by the export's theorem
    (`theoryMaudeVariants_correct`), and the rules built from them and
    their comparison with the file are the trusted Rust named below.
    `maude` and `native` read the same embedded files, which that test
    certifies, but they use a file however the theory's signature reads
    it, as upstream does. The file's signature is not the
    theory's: the file is right for a theory whose other equations do not
    change the variants of those four rules, as upstream assumes. A
    well-formed theory cannot change them: the parser rejects `exp`,
    `inv`, `mult`, `one`, `pmult`, `em` and the other builtin names in
    `equations:` (`RESERVED_BUILTINS`), and does not read `^` or `*`
    there, so every user equation's left side is rooted at a symbol of
    the user's, which variant narrowing of those four terms never meets.
    The building of intruder rules from variants, its filters
    (`intruder_rules.rs`) and the comparison of rules through the proved
    matcher are trusted Rust on every backend. The minimisation of intruder
    rules does not reject a pair of rules in Rust because their terms cannot
    unify (a clash of head symbols); the backend's unifier answers that.
  - The variants of a protocol rule around the backend's answer, on every
    backend (`variants_proto_rule` in `tools/rule_variants.rs`, as
    upstream's `variantsProtoRule`): the choice of the subterms to abstract
    (those under a symbol outside the signature's irreducible ones, and
    every variable), the fresh-redundancy filter that drops a variant
    identifying a fresh premise's term with a term of another premise
    (`isFreshRedundant`), the composition of each variant with the
    abstraction (`composeVFresh`), the normalisation of the result through
    the backend's normalizer, and `EquationStore::simp_disjunction`, which
    factors out what the variants share. The backend answers the variants
    of the abstracted terms and the normal forms.
  - The variants a theory supplies itself, on every backend: a rule's
    `variants` block (`rule (modulo AC)` items after the rule, as Tamarin
    prints them in `variants (modulo AC)` comments) is used as its variants
    as written
    (`closed_rules_ac` in `theory.rs`), and a top-level `rule (modulo AC)`
    intruder rule is added to the intruder rules the prover builds
    (`constraint/solver/context.rs`), as upstream treats both. Nothing
    computes or checks them. A block that omits a variant hides behaviour
    of the protocol; a declared intruder rule can only add to what the
    adversary can deduce. A proved-only run on a theory that supplies
    either says so once on stderr (`--quiet` drops it, standard output is
    unchanged):

    ```
    [Theory T] note: the theory's own variants are used as written, not computed or checked by proved code: 1 rule's `variants` block; results assume they are right, as Maude-based Tamarin also assumes
    ```

    No theory of the regression corpus supplies either (the blocks in its
    files are in comments); `csf26-ac/toy_voting_system/toyVotingSystem_semi_manual`
    supplies one.
  - The constraint rules that encode the built-in equations, like every
    other constraint-solving rule. These include forbidden exponentiation
    and pairing, impossible chains, and the sort checks of `Fr` facts in
    `contradictions.rs`.

  `TAM_MAUDE_CACHE_STATS=1` counts the solver's unifications, normal-form
  verdicts and matches on a line of their own,
  `[ALGEBRA_PROVENANCE] solver (…)`, next to the backend's tallies, which
  see only what reaches the backend. On proved-only its cells for answers
  settled in Rust are 0.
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
- **On native**, the reading of the port's and the variant export's replies
  as Maude replies, and the Maude backend's decoding and composition of them,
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
(`AlgebraSession`) is answered by a contract export of tamarin-algebra, or
with a family that a contract export has certified, and the constraint
solver's unifications, normal-form verdicts and matches all reach it. Each
answer is read through the trusted encoders and decoders above. A table the
certifier did not accept adds the premise that the equations are
convergent (see [Convergence](#convergence)). What Rust still decides on
proved-only is listed under the first item: the composition of the store's
split, which subterms are asked whether they are normal, the shape tests on
facts and the timepoints of guards, equality of terms in canonical form,
the rules built from variants and the pipeline around a protocol rule's
variants, and the variants a theory supplies itself.

Code that only proposes is not trusted. This covers the factoring that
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
`tamarin-algebra git:d76ec45… (the pinned revision), proofs checked`. The
source is `git:<commit>`, with `-dirty` where the checkout differs from
that commit (in `lean/`, `native/` or `build.rs`; in revisions of
tamarin-algebra that record more, in any tracked file, or by an untracked
file under `lean/`, `native/` or `src/`), or `sha256:<hex>` of the Lean
manifests and roots without Git data. Those later revisions also append
`+toolchain:<name>` where the Lean toolchain that built the source is not
the one its `lean-toolchain` names (an elan override, `ELAN_TOOLCHAIN`, a
linked toolchain), and `+lake:<path>` where `TAMARIN_LAKE` chose the Lake
binary; either makes it a source other than the pinned revision. A run on
native or proved-only prints the same line on stderr; `--quiet` drops it
unless it reads `PROOFS NOT CHECKED` or names a source other than the
pinned revision. Standard output does not change. The backend gate refuses
a binary whose line does not end in `proofs checked`, or does not say
`(the pinned revision)`, unless it is told otherwise for local development
(`--allow-unchecked-proofs`, `--allow-unpinned-algebra`).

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
