# Layout of a generated Lean module

`tamarin-rs --cert OUT.lean T.spthy` writes one Lean 4 source file. This
note describes its parts for someone auditing a module. It describes what
the exporter writes (`crates/tamarin-prover/src/certify/`); what each Lean
declaration means is defined by the TamarinDyLean checker. The golden files in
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

The file starts with a comment naming the generator, as `--version`
prints it without the build time, and, if the module embeds proof records
(section 4), their certificate format version, followed by `import Tamarin.DSL`. It then imports only the checker modules the evidence below
uses, for example `TamarinDyLean.Cert.Report` for proof logs,
`TamarinDyLean.Replay.Semantics` for concrete traces, and
`TamarinDyLean.Cert.Vacuity`, `Cert.NatOrder`,
`Cert.ActionOrigin`, `Cert.SourceLabels`, `Cert.Redundant` or
`Cert.Annotated` for the corresponding kinds of evidence.

## 2. The embedded theory

The input is embedded as spthy text and read by the Lean DSL:

- `open Tamarin.DSL` and `set_option tamarin.corpusLemmas true`;
- `set_option tamarin.certifyRedundantKU true` when a restriction names
  `KU` (section 3);
- `set_option tamarin.flags "A,B"` for the `-D` flags (and
  `quit-on-warning`) of the run, so `#ifdef` selects the same items;
- for a theory with `#include`, `set_option tamarin.includeDir` and a
  `#tamarin_sources` block with the text of every included file;
- the root file's text, verbatim up to the `end` of the theory, followed
  by `#end_spthy`.

The snapshot creates the parent directories of the included files. Use
direct relative paths. A path such as `a/../b.splib` works only if another
included file creates `a/` in the snapshot.

The DSL produces theory data `«T».deep` and lemma data `«T».«L».deep`.
It also defines a proposition `«T».«L»` for each trace claim. Lemmas that
refer to internal knowledge annotations have data only (section 7).
Compare the embedded text, includes and flags with the intended input
before reviewing the proofs.

For an accountability theory the embedded text is instead the translated
multiset rewriting model with its trace obligations, preceded by comments
saying so and giving the SHA-256 of the parsed root text.

With `--auto-sources`, when a completed proof relies on the generated
source lemma, its statement follows in a second small theory,
`«T».Certified.GeneratedSources`, with the single lemma `AUTO_typing`.

## 3. The per-theory evidence block

When the module contains a proof log (section 4) or an annotated witness,
the block `namespace «T».Certified` (with `set_option maxRecDepth
100000` for its kernel decisions) establishes, once for the theory:

- `T`, the embedded theory, and `V`, its rule variants. For a free
  signature with only the pairing equations `V` is `T.rules` and `triv`
  checks that no variant is needed. Otherwise `fams` is computed by
  evaluation and `checkVariants` (`V_some`, `V_eq`) checks it; DH theories
  also check the signature (`chk`) and the factor restriction (`facOk`).
- signature and rule checks such as `frag`, `sigOk` or `dhOk`, `rulesOk`,
  `resOk`, `pair` and `ground`;
- `T'`, the theory with the variant rules (with auto-sources, with the
  labelled source variants `W` of section 4);
- `E`: the equational theory, unifier contract and normal-form theorem
  for the variants, which every proof log below uses.

With a restriction naming `KU`, `S` is the theory with the book
restrictions and `redundant` checks that the `KU` restrictions are
redundant; each claim keeps the original restrictions.

## 4. Proof logs and the single `native_decide` batch

A completed Tamarin proof (an all-traces lemma that holds, or an
exists-trace lemma without a trace) is replayed from its proof record:

- `def theoryExport : String := r#"…"#`, at the end of the block of
  section 3, is the theory file and `def exportJson` in `«T».Certified.«L»` the lemma's proof
  record, in the format of [certificate-format.md](certificate-format.md),
  embedded as raw strings;
- `«T».Certified.«L»` defines `L` (the lemma, or for an exists-trace lemma
  its universal negation), its guarded form `g` with `conv`, and `extra`,
  the statements of the lemmas its proof may use (source and reuse
  lemmas, each proved earlier in the same module);
- one further `«T».Certified` block holds the batch: `builtAll` rebuilds
  all proofs from the records in one evaluation (`buildFile`), and each
  `«L».built` selects its own result;
- `batch0`, `batch1`, … form one conjunction of the checks of all
  lemmas, `batchk := reportCheck "L" … (check of L) && batch(k+1)`. Lemmas
  with the same ordered assumptions share a prepared table
  (`preparedk`).

The theorem `checks0 : batch0 = true := by native_decide` is the one
`native_decide` that checks all proof logs; the theory-wide checks of
section 3, `original` and the trace replays have their own. Each `checksk`
is the right conjunct of the previous one. In each lemma's namespace:

- `check` is the left conjunct of its `checksk`;
- `valid` proves the assumptions `extra` from the `no` theorems of the
  lemmas they name;
- `no` states that `T'` has no counterexample to `L` (`E`'s soundness
  applied to `check`);
- with auto-sources, `original` transfers `no` from the labelled rules
  back to the variants of the input rules;
- `holds` derives `Tamarin.Semantics.Holds` on the trace semantics from
  `no`, for a lemma that names no `KU` or `KD` (`noKU_L`); a lemma that
  does gets `annotated` instead (section 7).

## 5. Trace replay blocks

Concrete executions are checked against a DyLean model generated from the
embedded theory: `#tamarin_dylean «T».deep as TamarinReplay.«T»`, followed by
`#tamarin_model_correspondence` and `theoryData_eq`, which identifies the
model's theory with `«T».deep`. Keeping the replay model outside the
theory namespace prevents user declarations from shadowing Lean names
in the generated correspondence proof. If the theory name coincides with
the replay namespace, the exporter appends `_` to the namespace.

Each trace lemma has a block `namespace TamarinReplay.«T».«L»`: states `s0`,
`s1`, … built by `runStep` from inputs `ik` (a protocol rule with its
variable bindings `bsk`, an attacker send with its deduction recipe, or a
fresh value), and the theorems `rk` that each state is reachable,
`linear`, and `restrictions_hold`. Each value the attacker deduces by a
destructor or constructor gets one definition `recipek : Deriv`, which
later recipes name instead of repeating it. It ends with one of

- `proof` for an exists-trace witness,
- `refutation` for an attack on an all-traces lemma,
- `sent` for a witness of a formula that names `KU` (section 7).

## 6. Other direct evidence

For some completed proofs Lean can check the result directly.

- When no active rule emits an action required by a guard, Lean checks
  the absence against the embedded rules (`Tamarin.Cert.Vacuity.holds`
  or `.noTrace`). The exporter reports vacuity on standard error.
- For theories with natural numbers the checker provides tactics for
  natural-number order (`certify_nat_order`) and action origin
  (`certify_origin_no_trace`).

For a refuted exists-trace lemma the origin tactic considers one
action or two actions on the same message. It can rule out an action
through distinct public constants, a state premise with no producer or
a contradictory natural-number restriction. For two actions it can
also distinguish a fresh value from a decryption guarded against
cancellation. The exporter checks only necessary conditions. Lean must
still check the resulting proof.

## 7. The public declarations

Each selected lemma ends in one public declaration, followed by
`#print axioms` for it. An `annotated` theorem from a proof log depends on
the lemma's `no`, so its report covers both; one from an annotated witness
(a trace) has no `no`. Standard error lists these names after a
successful export.

| declaration | statement |
|---|---|
| `«T».«L».certified` | `Holds FV PV «T».deep «T».«L».deep`: an all-traces lemma holds, or an exists-trace lemma has a trace |
| `«T».«L».attack` | `¬ Holds …` for an all-traces lemma, by a concrete trace |
| `«T».«L».noTrace` | `¬ Holds …` for an exists-trace lemma: no trace satisfies it |
| `«T».Certified.«L».annotated` | `HoldsOnAnnotations` or `WitnessOnAnnotations`: the statement concerns Tamarin's annotated normal graphs, where `KU` and `KD` are deduction annotations, not `Holds` on the trace semantics |
| `«T».Certified.AUTO_typing.no` | the generated source lemma, on the labelled rules only; it supports the other proofs and is not a claim about the input |

`FV` and `PV` are the semantics' concrete types of function and public
names. For an accountability theory, each declaration concerns one
translated trace obligation; it does not state that the accountability
lemma holds, and its RP condition remains unproved.
