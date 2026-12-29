# Layout of a generated Lean module

`tamarin-rs --cert OUT.lean T.spthy` writes one Lean 4 source file. This
note describes its parts for someone auditing a module. It describes what
the exporter writes (`crates/tamarin-prover/src/certify/`); what each Lean
declaration means is defined by the Lean checker. The golden files in
`crates/tamarin-prover/tests/fixtures/certify/` show the Lean scaffold.
They replace each embedded record with its size and digest, so they
cannot be checked directly in Lean.

Every exported claim must have a verdict from the Rust prover. A
completed proof verifies an all-traces lemma or refutes an exists-trace
lemma. A found trace refutes an all-traces lemma or verifies an
exists-trace lemma. If a selected lemma or a required dependency has no
verdict, `--cert` reports the reason and leaves the destination untouched.

Below, `«T»` is the theory name and `«L»` a lemma name. Every name is
written in guillemets, so any spthy identifier is a Lean name. Each block
below is one `namespace … end`, whose options and `open`s end with it;
one blank line separates its declarations or groups of declarations.

## 1. Header and imports

Every file declares `#tamarin_certificate_version 8` after its imports.
The reader requires an exact match, even for a trace witness without
proof records. The exporter sets `MODULE_VERSION` in `certify/model.rs`.
Lean checks it in `TamarinCertCore.Version`. If the versions differ,
use the matching checker or regenerate the module. The version command
also selects Rust whitespace rules for the embedded source and its includes.
This matters after the opening quote of a public name, where Rust skips
U+0085, U+2028 and U+2029 along with other whitespace.

The header comment identifies the Rust build. For embedded proof records
it also gives the [record format](certificate-format.md), which the reader
checks separately in the JSON header. Neither version pins a particular
Lean toolchain or checkout. Lean still checks the proof of each declaration.

The module imports `Tamarin.DSL`, `TamarinCertCore.Version` and only the other
modules the evidence below uses. Proof logs use `TamarinCert.Report`, trace verdicts use
`TamarinCertCore.TraceResult`, and concrete witnesses use
`TamarinDyLean.Replay.Semantics`. Embedded includes use
`TamarinShared.DSL.Sources`.

The [checker script](../README.md#lean-certificates) runs Lean in the joint
`tests/` package. Its [audit](#8-what-the-checker-accepts) covers every
declaration, including helpers omitted from `#print axioms`.

## 2. The embedded theory

The input is embedded as spthy text and read by the Lean DSL:

- `open Tamarin.DSL` and `set_option tamarin.corpusLemmas true`;
- `set_option tamarin.certifyRedundantKU true` when a restriction names
  `KU` (section 3);
- `set_option tamarin.flags "A,B"` for the `-D` flags (and
  `quit-on-warning`) of the run, so `#ifdef` selects the same items;
- for a theory with `#include`, `set_option tamarin.includeDir` and a
  `#tamarin_sources` block with the text of every included file;
- the theory from the root file through its closing `end`, followed by
  `#end_spthy`. The exporter converts CRLF line endings to LF.

The exporter skips leading whitespace, `//` comments and nested `/* … */`
comments in the root file. Before `theory`, the Lean DSL treats these
comments as standalone commands, which the certificate gate rejects.
Comments inside the theory are preserved.

The snapshot records files as `("path", "text")` and any additional
directories as `("path")`. For example, reading `a/../b.splib` requires
`a` to exist even when it contains no included files. A path that leaves
the input directory cannot be embedded.

The DSL produces theory data `«T».deep` and lemma data `«T».«L».deep`.
It also defines a proposition `«T».«L»` for each trace claim. Lemmas that
refer to internal knowledge annotations have data only (section 7).
Compare the embedded text, includes and flags with the intended input
before reviewing the proofs.

For an accountability theory the embedded text is instead the translated
multiset rewriting model with its trace obligations, preceded by comments
saying so and giving the SHA-256 of the parsed root text.

With `--auto-sources`, the statement of a verified generated source
lemma follows in a second small theory,
`«T».Certified.GeneratedSources`, with the single lemma `AUTO_typing`.

## 3. Theory definitions and evidence

A module with a proof log, annotated witness or construction defines
the theory in `«T».Certified`. The definitions precede the proof logs.
Once the batch is defined, the module proves the theory-wide conditions
in the same namespace. Both blocks use `set_option maxRecDepth 100000`.

- `T`, the embedded theory, and `V`, its rule variants. For a free
  signature with only the pairing equations `V` is `T.rules` and `triv`
  checks that no variant is needed. For numeric evidence Lean uses
  `numericVariants`. The proof of `E` applies `Evidence.of_numeric` or
  `Evidence.of_numericDH`, discharging the variant obligations directly.
  For the remaining signatures Lean evaluates
  `computeVariants` with `native_decide`. This places variant computation
  and its signature check under the same native evaluation trust assumption
  as proof replay. The module proves success (`V_some`, `V_eq`) and
  completeness (`hvc` via `variantsComplete_of_compute`). The signature
  check (`chk`) follows from `V_some`. DH theories also check the
  factor restriction (`facOk`).
- signature and rule checks such as `frag`, `sigOk` or `dhOk`, `rulesOk`,
  `resOk`, `pair` and `ground`;
- `T'`, the theory with the variant rules (with auto-sources, with the
  labelled source variants `W` of section 4);
- `E`: the equational theory, unifier contract and normal-form theorem
  for the variants, which every proof log below uses.

For a theory with `KU` restrictions, `S` retains the ordinary restrictions.
If Lean proves that ordinary restrictions already exclude all the relevant
guards (`redundant`), the module can still state trace results. Otherwise
`tamarin.graphData` emits data without trace propositions. The representation
theorem then covers `S`, and the proof checker applies **all** restrictions
to the graph of the original theory `T`.

For example, forbidding `KU(a ++ b)` can exclude every representation of
a send of `a ++ b ++ c`. The underlying ordinary trace has no `KU` actions.
A proof excluding such representations cannot rule out the ordinary send.

## 4. Proof logs and the single `native_decide` batch

A completed Tamarin proof (an all-traces lemma that holds, or an
exists-trace lemma without a trace) is replayed from its proof record:

- `def theoryExport : String := r#"…"#`, at the end of the theory
  definitions, is the theory file and `def exportJson` in `«T».Certified.«L»` the lemma's proof
  record, in the format of [certificate-format.md](certificate-format.md),
  embedded as raw strings. The rules record comes first. Each source
  follows its dependencies, with ties broken by digest. This order is
  independent of worker scheduling;
- `«T».Certified.«L»` defines `L` (the lemma, or for an exists-trace lemma
  its universal negation), its guarded form `g` with `conv`, and `extra`,
  the statements of the lemmas its proof may use (source and reuse
  lemmas, each proved earlier in the same module);
- one further `«T».Certified` block holds the batch: `builtAll` rebuilds
  all proofs from the records in one evaluation (`buildFile`), and each
  `«L».built` selects its own result;
- `batch0` lists all proof checks in file order. Each `batchk` names
  the suffix starting with proof *k*. Lean prepares the inputs before
  scheduling each Boolean check on its worker pool. Lemmas with the
  same ordered assumptions share a prepared table (`preparedk`).

One `native_decide` checks all proof logs. For `computeVariants`,
`allChecks` proves the variant conditions and `CertReport.checkBatch batch0 = true`
together so both checks use the same computed rules. The theorem
`checks0` is the second projection of `allChecks`. In the other cases
`native_decide` proves `checks0` directly. Results are read in file order
so the first failing lemma is deterministic. `CertReport.tail` derives
the theorem for each subsequent suffix.

For natural numbers, Lean translates positive sums, equalities and
strict or negated comparisons in the current proof state into integer
bounds. It checks an inferred comparison by deriving a contradiction
from its negation. The elimination procedure limits the number of new
bounds, so some valid consequences can remain undecided. A proof step
that needs such a consequence must supply another checked derivation.

When a proof reuses ordinary trace theorems directly, the module proves
`check` and derives `holds` with `holds_of_trace_reuse`. It skips the
intermediate graph declarations `valid` and `no`. The other proof logs
use the following declarations in each lemma’s namespace.

- `check` follows from `CertReport.head` applied to `checksk`;
- `valid` proves the assumptions `extra` from the `no` theorems of the
  lemmas they name;
- `no` states that `T'` has no counterexample to `L` (`E`'s soundness
  applied to `check`);
- with auto-sources, `original` transfers `no` from the labelled rules
  back to the variants of the input rules. The generated source lemma
  has no `original`, as its formula names the labels. Its `labels` checks
  `sourceLabelsOk`: the labelled variants `W` add to the variants `V`
  only actions whose names no rule and no restriction uses. Its
  `annotated` then states `no` on the labelled representations of the
  admissible traces (section 7);
- `holds` derives `Tamarin.Semantics.Holds` when both the formula and
  restrictions have an ordinary trace interpretation. The alternative
  `annotated` statement applies to normal representations (section 7).
  A closed search for an existential proves its universal negation.

Both quantifiers use the same relation between a trace and a graph.
`Represents T` requires a normal graph, satisfaction of every restriction
on that graph, and a correspondence preserving the order and content of
every observable action in both directions. The underlying trace must
satisfy the ordinary restrictions. A universal claim ranges over every
such pair. An existential needs one pair satisfying the formula.

When the KU restrictions are redundant, `restricted_iff_annotations`
relates this interpretation to `HoldsOnAnnotations` and
`WitnessOnAnnotations`. Given trace coverage, an ordinary `TraceResult`
transfers with its verdict unchanged (`TraceResult.onRestrictedAnnotations`).
For a closed existential search on restricted graphs,
`noWitness_of_negation` rules out a witness on precisely the same domain.

## 5. Trace replay blocks

A solved constraint system can still contain unsolved KU actions. A
missing action in this partial graph gives no evidence of its absence
in a normal representation. For example, AC regrouping can require
additional earlier actions. For a positive KU action with an
independent existential timepoint, Lean can recover the annotation from
a send. This also works for witnesses involving protocol rules.

For time ordering, absence of an annotation or restrictions on KU,
the exporter can complete a solved graph of public constructors and
sends. The `rows` declaration lists `.ku` and `.send` steps. For multiset
union, removing each distinct operand once gives the immediate predecessors.
Repeating the operation covers every nonempty submultiset with its original
multiplicities. The exporter limits a recipe to 4096 distinct KU steps.

`TamarinDyLean.Cert.GraphReplay` checks that each constructor has its inputs,
each KU is new modulo the axioms and every required predecessor is earlier.
It constructs an ordinary execution and a normal graph with matching visible
actions. It checks all restrictions and the requested verdict on that graph.
The result is `HoldsOnRestrictedAnnotations` for an existential or its
negation for a universal counterexample. This replay supports ground
messages and time quantifiers under standard deduction rules. It can
decline an order comparison between times outside the trace.

Concrete executions are checked against a DyLean model generated from the
embedded theory: `#tamarin_dylean «T».deep as TamarinReplay.«T»`, followed by
`#tamarin_model_correspondence` and `theoryData_eq`, which identifies the
model's theory with `«T».deep`. Keeping the replay model outside the
theory namespace prevents user declarations from shadowing Lean names
in the generated correspondence proof. If the theory name coincides with
the replay namespace, the exporter appends `_` to the namespace.

The block for a trace lemma, `namespace TamarinReplay.«T».«L»`, supplies a
`program` of replay instructions. Each instruction generates a fresh value,
sends a message with a deduction recipe, or applies a rule by index with
its variable bindings and input handles. Handles refer to entries in the
trace prefix. An instruction may produce several entries.

The theorem `success` checks that `Replay.execute theoryData program`
succeeds. The resulting `finalTrace` comes with a proof of reachability.
The module also proves `linear` and `restrictions_hold`. Lemmas with identical
execution blocks in the same theory share these declarations. Each lemma
checks its own formula on that execution and supplies one of

- `proof` for an exists-trace witness,
- `refutation` for an attack on an all-traces lemma,
- `sent` for a witness of a formula that names `KU` (section 7).

## 6. Other direct evidence

For some completed proofs Lean can check the result directly.

- When no active rule emits an action required by a guard, Lean checks
  the absence against the embedded rules (`Tamarin.Cert.Vacuity.holds`
  or `.noTrace`). The exporter reports vacuity on standard error.
- For theories with natural numbers the checker provides a tactic for
  counter order (`certify_nat_order`). A no-trace result can use the
  graph proof of the negated existential, including state transitions
  leading to the actions in the claim.
- When an annotated proof needs counters, Rust retains its graph records
  and the records of its transitive proof dependencies. Lean checks rule
  variants and residual AC equations with `TamarinCert.Algebra.Numeric`.
  The graph result still distinguishes `HoldsOnAnnotations` from `Holds`.
- For ordinary claims Rust also requests the graph when the solver
  handles a knowledge goal or splits a natural-number comparison, or
  when the claim needs comparison hypotheses or a numeric conclusion.
  It keeps the graph for witnesses that may need a reusable lemma or two timepoints
  in scope together when the proof uses sources or induction.
  Graph replay requires graph proofs of all visible assumptions.
- A source-free, non-inductive proof may combine ordinary and
  annotated universal results on a graph representing the current trace.
  The premises may all come from direct proofs. Lean checks the proof
  with an empty source table. Its ordinary trace conclusion can support
  another such proof, even when the original graph lemma is hidden.
  It cannot discharge a premise requiring validity on every normal graph.
- A generated source lemma requires its own graph proof on the labelled
  rules. If the input already declares `AUTO_typing`, that declaration
  remains a user claim even when the prover adds source labels to rules.
- For other ordinary universal claims with counters,
  the exporter projects premise resolutions from the completed proof
  and its precomputed sources. An empty path selects the guard firing.
  `Tamarin.Cert.NatReplay.sound` checks the guarded implication against
  every emitter and every producer along the selected premises. Lean
  checks witnesses, action times, equalities modulo the signature's
  AC axioms and strict order witnessed by a positive difference.
  These paths are hints. They cannot exclude an inconvenient producer.
  If replay does not close the goal, Lean tries
  `Tamarin.Cert.RuleInvariant.sound`. This checks how action arguments are
  introduced and copied through state. It can prove equations with
  existential witnesses, joint action origins with optional time bounds,
  uniqueness from a fresh allocation and message subterm relations
  preserved across state transitions. Candidate premise positions are
  pruned until each surviving position has support from every producer.
  Lean checks the result on the original rules after Rust completes the proof.
  It tries the order tactic last because that tactic can expand the whole theory.

For a refuted exists-trace lemma the origin tactic considers one
action or two actions on the same message. It can rule out an action
through distinct public constants, a state premise with no producer or
a contradictory natural-number restriction. For two actions it can
also distinguish a fresh value from a decryption guarded against
cancellation. The roles follow from the action emitters, independently
of conjunct order, binder order and the position of the fresh value.
The exporter checks only necessary conditions. Lean must
still check the resulting proof.

## 7. The public declarations

Each ordinary trace verdict projects the proof of the DSL proposition
`«T».«L»` or its negation from a `Tamarin.Cert.TraceResult`. For example,
`«T».«L».attack.result` establishes membership in the embedded theory,
checks that the formula uses only trace actions, checks the restrictions
and the all-traces quantifier, and proves `¬ «T».«L»`. The checks are
required even for a negative verdict. Graph results use their own types.

Each selected lemma ends in a public declaration, followed by
`#print axioms` for it. An `annotated` theorem from a proof log depends on
the lemma's `no`, so its report covers both; one from an annotated witness
(a trace) has no `no`. Standard error lists these names after a
successful export.

| declaration | statement |
|---|---|
| `«T».«L».certified` | `Holds FV PV «T».deep «T».«L».deep`: an all-traces lemma holds, or an exists-trace lemma has a trace |
| `«T».«L».attack` | `¬ Holds …` for an all-traces lemma, by a concrete trace |
| `«T».«L».noTrace` | `¬ Holds …` for an exists-trace lemma: no trace satisfies it |
| `«T».Certified.«L».annotated` | `HoldsOnAnnotations` covers every normal representation of each admissible trace. `HoldsOnRestrictedAnnotations` checks those satisfying the full set of restrictions on the graph. `WitnessOnAnnotations` exhibits a representation satisfying the formula. |
| `«T».Certified.AUTO_typing.annotated` | `HoldsOnLabelledAnnotations FV PV T V W`, for the generated source lemma. Its formula names the labels that `--auto-sources` adds to the rules, so it states nothing about the input rules alone. Each admissible trace of the input has a normal representation over `V`, each representation has a normal labelling over `W` (the same graph with the labels as further actions), and the formula holds on every such labelling. The proofs that assume the lemma use its `no` and return to the input rules by `original`. |

`FV` and `PV` are the types of fresh and public values, respectively
(`Nat` and `ByteArray`). For an accountability theory, each declaration concerns one
translated trace obligation; it does not state that the accountability
lemma holds, and its RP condition remains unproved.

## 8. What the checker accepts

`scripts/lean_checker.sh check` requires at least one verdict. Acceptance
means that the reported theorems passed the checks below. A certificate
can cover a subset of the lemmas, so compare the report with the lemmas
you selected and the embedded theory with your original input.

### Before elaboration

The [gate](../scripts/certificate_gate.lean) checks the header before
loading imports. It then checks each command before passing it to Lean.
This order prevents a certificate from introducing syntax or macros that
would change how Lean reads later commands.

The gate allows a limited set of imports, options, library commands,
namespace commands and `#print axioms`. The input theory and any generated
source theory must precede the first `def` or `theorem`. The gate checks
each declaration down to its nested terms, tactics and scoped options.
It records which constants each `theory` command introduced and passes
that information to the audit alongside the compiled module.

### After compilation

The [audit](../scripts/audit_certificate.lean) imports the compiled module
in a separate process. It checks both the names and the types of verdicts.
For example, a valid proof about one lemma cannot serve as a verdict for
another just by renaming the theorem. The audit also rejects declarations
that state a recognized verdict under an unexpected name.

- **Trace verdicts.** A theorem named `«T».«L».attack.result` must have
  exactly the type `TraceResult «T».deep «T».«L».deep .attack`. The same
  rule applies to `certified` and `noTrace`. The theory reader must have
  declared both constants.
- **Graph verdicts.** A theorem named `«T».Certified.«L».annotated` must
  match a [graph predicate](#7-the-public-declarations) for the named lemma.
  The audit checks that `V` derives from the input rules and that the
  deduction normal form matches the theory's builtins. The theorem may use
  `FV` and `PV` or quantify over value types with the library's required
  instances and injective public constants. Extra hypotheses are rejected.
  A proof of `¬ HoldsOnRestrictedAnnotations …` also requires coverage from
  `«T».Certified.E`. Without coverage, the predicate could fail simply
  because an admissible trace has no graph.

The audit rejects unsafe or partial declarations and replacements for
compiled definitions. It follows imported dependencies transitively,
allowing only `propext`, `Classical.choice` and `Quot.sound` as imported
axioms. Local axioms must match the naming convention and type used by
`native_decide` (`e = true` for a closed Boolean expression `e`).

### Reading the report

The audit lists verdicts in source order, followed by any settings for
`tamarin.flags`, `tamarin.certifyRedundantKU` and `tamarin.graphData`.
This excerpt shows a graph verdict with the standard deduction normal form.

```
Lean accepted …/Construction.lean (4 verdicts on theory Construction audited)
  repeated_absence: not HoldsOnRestrictedAnnotations (graph-level; normal form std)
  ...
```

Checking relies on Lean's kernel and elaborator, the compiler and
interpreter used by `native_decide`, and the checker library's theory
reader, definitions and tactics.
