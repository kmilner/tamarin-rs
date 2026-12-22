# Proof certificates, format 8

A certificate records how Tamarin's constraint solver proved one lemma. It
contains the proof tree and, for every step of the tree, a log of the
solver's rule applications. A checker can then rebuild each constraint
system and justify each step on its own terms, without running Tamarin.

**Conventions.** MUST, MUST NOT and MAY are used as in RFC 2119.

- An *exporter* writes certificates. A *consumer* reads them.
- "Tamarin" means the Haskell `tamarin-prover`. It is the normative
  definition of every solver rule named here.
- The Rust prover `tamarin-rs` is the reference implementation of the
  exporter.

**Citations.** Each item cites its sources like this:

- **HS:** the normative Haskell function, given as a path relative to the
  tamarin-prover repository plus the function name.
- **RS:** the Rust function that emits the item, given as a path relative to
  `crates/tamarin-theory/src/` in tamarin-rs plus the function name.

The citations use these path abbreviations:

| abbreviation | path |
|---|---|
| `S/` | `lib/theory/src/Theory/Constraint/Solver/` (HS) |
| `Sys.hs` | `lib/theory/src/Theory/Constraint/System.hs` |
| `Guarded.hs` | `lib/theory/src/Theory/Constraint/System/Guarded.hs` |
| `EqStore.hs` | `lib/theory/src/Theory/Tools/EquationStore.hs` |
| `IntruderRules.hs` | `lib/theory/src/Theory/Tools/IntruderRules.hs` |
| `InjFacts.hs` | `lib/theory/src/Theory/Tools/InjectiveFactInstances.hs` |
| `Rule.hs` | `lib/theory/src/Theory/Model/Rule.hs` |
| `LTerm.hs`, `Term.hs`, `Unification.hs`, `Substitution.hs` | `lib/term/src/Term/…` |
| `Disj.hs` | `lib/utils/src/Control/Monad/Disj.hs` |
| `s/` | `constraint/solver/` (RS) |
| `eqstore.rs` | `tools/equation_store.rs` (RS) |

JSON shapes are written as `{"key", "key2"?: value}`:

- a bare key stands for a field described in the text;
- `?` marks an optional field;
- `[x]` is a list of `x`.

Key order inside an object is not significant.

## 1. Records in a Lean module

Run `tamarin-rs --cert Model.lean Model.spthy`. In the
[generated module](certificate-lean-module.md), `theoryExport` contains the
shared JSON Lines records and each `exportJson` contains one proof tree.
Trace witnesses use a separate execution program. Check the module in Lean
before relying on any result.

The file names below identify the private staging files used during assembly.
A single run owns its scratch directory. Only the Lean module is published.

**Version.** Every lemma file, error file and theory file header carries
`version`. This document describes version 8. A consumer MUST reject a
file whose `version` it does not know, and MUST NOT read it as the nearest
known version.

**Exporter options.** Within version 8 an exporter MAY write compact
forms, which `tamarin-rs` uses in Lean modules:

- `"clash": true` in place of the two witnesses of a shape clash (§5). A
  consumer recognises it by the value `true` where an object would be.
- omitted premise candidates in a source record (§5). They carry no
  marker. A consumer that reads these records MUST NOT assume that the
  listed candidates of such a premise are complete; it checks every rule
  conclusion that could connect to it.
- Shared terms in a substitution family (§1.4).
- A direct fresh ordering with just the fresh variable as its witness (§6).
- The distinct variable domain `posedVars` instead of the `eqs` and
  `posed` equation arrays of a unification event (§7).
- `"kept": 0` when the ordered list is exactly `from` (§7). Absence of
  `kept` remains distinct from a reference to an empty list.
- An `allInst` event without `instance` MAY omit `implied`. The consumer
  instantiates the clause with `inst` and checks the guards (§6).

### 1.1 Lemma file

A lemma whose proof is inside the fragment (§9) has this lemma file:

```
{"version": 8, "theory", "lemma",
 "fragment"?: false, "reasons"?: [string], "forced"?: true,
 "restrictions"?: [{"name", "safety"}],
 "theoryFile": "T.theory.jsonl",
 "rules": "sha256:<hex>", "sources": ["sha256:<hex>"],
 "logs": table, "proof": node, "prunedOther": [pruned]}
```

The fields are as follows.

- `rules` is the digest of the theory file's `rules` record (§1.2).
- `sources` is a list of digests of `source` records. Every source
  reference in the lemma file is an index into this list:
  - `srcId` of a node;
  - `srcId` of a `source` event;
  - `srcId` of a `pruned` entry.
- `logs` is the lemma file's log table (§1.4). Every `"log": k` and every
  node `log` is an index into `entries` in this table.
- `proof` is the root proof node (§4).
- `prunedOther` holds the entries for source cases that did not fit the
  goal they were applied to in the proof (§5). Proof nodes refer to them by
  index.
- `restrictions` is present only when the root method is `induction` (§6.9).
- `fragment`, `reasons` and `forced` are described in §9.

A lemma outside the fragment that is not force-exported has a short file:
`{"version", "theory", "lemma", "fragment": false, "reasons"}`.

If replay fails, Rust reports the failure and supplies no proof tree.

### 1.2 Theory file

The theory file is a JSON Lines file.

- **Line 1** is the header `{"version": 8, "theory": "T"}`.
- **Every other line** is a record, in one of two forms:
  - `{"digest": "sha256:<hex>", "rules": R}`
  - `{"digest": "sha256:<hex>", "source": S}`
- **Digest.** `<hex>` is the lowercase SHA-256 of the exact bytes of `R` or
  `S` as they appear in that line. No canonical form is required. Two
  exporters, or two runs, MAY write different bytes, and so different
  digests, for equal content.
- **Records form a set.** Each digest appears at most once, and records
  come in no defined order.
- **Exporter duties.** Lemmas share the theory file. Writers MUST serialize
  updates and append only records whose digests are absent. Existing records
  MUST keep their exact bytes. Rust creates a new file for each session and
  holds a session lock while appending (`s/cert/sources.rs`, `PublishedTheory::append`).

`R` is `{"protocol": [rule], "construct": [rule], "destruct": [rule]}`.

- These are the theory's rules as the solver classifies them, in the order
  of Tamarin's `crProtocol`, `crConstruct` and `crDestruct` (HS: `Sys.hs`
  `ClassifiedRules`).
- The rule encoding is described in §3.4.
- Rule references (§3.5) index into these lists.
- RS: `s/cert/export.rs` `export_proof`.

### 1.3 Source records

Tamarin precomputes *sources*. The Lean exporter records method evidence
during search for universal lemmas, including when checking saved proofs.
It defers recording for existential lemmas, saved proofs containing a
`SOLVED` leaf, time-limited searches and sessions that disable source sharing
or retain every system. A concrete trace uses only the solved system, so
recording its proof tree would be wasted. When a universal lemma yields a
trace, the batch defers recording for subsequent lemmas until another
universal proof closes. Workers use the latest available result only to
decide when to record. If a deferred search closes a proof, the exporter
replays its methods to collect evidence.

Both recording paths compute source derivations on demand and share them
across proofs in a batch. Only the steps selected for the final proof
contribute logs. They receive their numbers in case-name order at export,
independent of worker scheduling and iterative deepening.

- A source is a case distinction for a generic goal: the first premise of
  each protocol fact tag, and the `KU` actions of a fresh variable and of
  each function symbol.
- The precomputation saturates the sources against one another in passes.
- The solver then applies a source to every goal it matches.
- HS: `S/Sources.hs` `precomputeSources`, `initialSource`,
  `saturateSources`, `refineSource`, `solveAllSafeGoals`,
  `refineWithSourceAsms`, `applySource`.
- RS: `s/sources.rs` `initial_source_cases`, `saturate_sources_with_simp`,
  `refine_one_source`, `refine_with_source_asms`, `apply_source`.

A source record has this shape:

```
S = {"goal", "refined": bool, "refs": ["sha256:<hex>"],
     "logs": table, "cases": [{"log": k}], "pruned": [pruned]}
```

- `goal` is the generic goal (§3.8).
- `refined` names the set the source belongs to:
  - `false`: the raw sources, from the safety restrictions alone;
  - `true`: the raw sources with the `[sources]` lemmas added to every case
    and saturated again.

  A lemma marked `[sources]` is proved with the raw set. Every other lemma
  is proved with the refined set.
- `refs` lists the digests of the sources the record refers to. Every source
  reference inside `S` is an index into `refs`.
- `logs` is the record's own log table. Every `"log": k` inside `S` is an
  index into it.
- `cases[c].log` is the derivation of case `c`, and `c` (its position in
  `cases`) is the case id.
  - The derivation starts with the `solveGoal` of the generic goal.
  - It runs through every pass of the saturation; each pass continues the
    logs of the pass before.
  - Each pass ends with the restriction of the store to the goal's variables
    (`restrict`, §6.5).
- `pruned` holds the branches dropped while computing the source (§5).
  An entry for a failed application of an earlier source names both
  `srcId` (an index into `refs`) and `caseId`. A branch dropped while
  computing the source itself has neither field.

**Passes.** Pass n+1 applies the sources of pass n that have at most one
case, to the cases of pass n.

- A `source` event inside a case's log therefore names a source of an
  earlier pass.
- The proof applies sources of the last pass of its set.
- Records form a DAG through `refs`. A conforming exporter MUST NOT write a
  cycle.

### 1.4 Logs

A log table belongs to one lemma file or one source record. Numbering
starts at zero in each table. All four arrays are required, even when empty.

```
table = {"entries": [log], "events": [event], "vars": [var], "unifiers": [family]}
family = [substitution] | {"terms": [entry], "rows": [[[int, int]]]}
tail  = [event_index | [earlier_entry_index, offset, length]] | earlier_entry_index
log   = {"ev": tail}
      | {"base": b, "n": m, "ev": tail}   (b < own index)
```

An integer `ev` refers to the literal
`ev` array of a strictly earlier entry in the same table. Reject forward,
self and chained references. Only the indices are shared. Expand this
array after the current entry's own prefix and apply substitution deltas
in the current log's domain. Never copy a decoded substitution from the
referenced entry.

A triple in a suffix copies a nonempty
range of literal event indices from the specified earlier entry's own
suffix array. The zero-based offset counts encoded items, so a preceding
triple occupies one position. Reject out-of-bounds ranges, references to
whole-suffix aliases, and ranges containing other triples. As with whole
suffixes, apply deltas in the receiving log.

A top-level `source` event can replace its `new` variable list,
`app` application log or `goal` object with the index of an earlier source
event in the same event table. Copy the corresponding decoded field.
Each application starts with an empty substitution domain, so its
decoded events are independent of the surrounding log.

An event index selects one element of `events`. A repeated index denotes
another occurrence of the same event. It has the substitution domain of
its own position in the reconstructed sequence. Each index MUST refer
to an existing element in its table. Expand the following fields before
interpreting events, including inside the `app` of a `source` event:

- In `rename.eliminated`, `rename.map`, `source.new`, `source.inst` and `eqs.posedVars`,
  and in `i`, `j` and `witness` of a direct fresh ordering, a variable
  can be a literal or its index into `vars`. Identity includes the name,
  index and sort.
- In an `eqs` event, `unifiers` can be an inline family or an index into
  the table's `unifiers`. Preserve order because `k` selects an arm.
- In the same event, the integer zero in `eqs` or `chosen` repeats the
  array in `posed` or `free`, respectively. An empty array is literal.

The two forms of a log entry have the following semantics.

- The second form denotes the first `m` events of the resolved log `b`,
  followed by `ev`. Require a positive length no greater than the size of
  log `b`. A prefix always starts at zero. Reject an explicit `from` field.
- Resolution is recursive, and `b` is always smaller than the log's own
  index.
- Sharing is optional for exporters; a consumer MUST resolve it.
- A consumer MUST NOT draw any meaning from which logs share events.
- RS: `s/cert/write.rs` `LogTable` indexes each prefix by event identity.
  A copied system shares the events of its log. Each branch inherits its
  longest shared prefix from the first row containing that prefix.

Some logs continue an earlier log:

- a step's log continues the logs of the steps above it (§4);
- a `pruned` entry's log continues its step (§5);
- an `app` continues the case log (§6.5).

In each case the solver state carries over. Two kinds of state are written
as deltas against earlier events, and they carry over differently:

- **`subst` domain** (§6.4): the delta does not carry over. Its state
  starts empty at the start of each resolved log and at the start of each
  `source` event's `app`.
- **Disjunction listings** (`eqDisj`, §7): they carry over along the
  continuations listed above.

**Shared fields in standalone Lean modules.** The
[standalone module interface](certificate-lean-module.md#1-header-and-imports)
also permits these encodings within a log table.

- A singleton array `[event]` marks an event containing variable references.
  Recursively replace each object of the form `{"$v": k}` with `vars[k]`
  before expanding event fields. An integer
  in a `v` field of a term or substitution binding also indexes `vars`.
  For example, `{"v":2}` expands like `{"v":{"$v":2}}`. Reject missing
  indices and additional fields on a `$v` reference. Bound variables
  keep their own representation.
- In `rename.map` and `source.inst`, read the array left to right. A
  literal pair `[x, y]` maps `x` to `y`. A number `2*i` maps `vars[i]` to
  itself. A number `2*i+1` consumes the following index `j` and maps
  `vars[i]` to `vars[j]`. Reject missing or out-of-range indices.
  Preserve order and identity mappings because their domains matter
  to replay. For example, `[4,1,3]` encodes `[[2,2],[0,3]]` by index.
- In top-level events, `rename.map` and `source.inst` may each contain
  `[row, offset, length]` triples. Copy a nonempty range of literal numbers
  from the mapping of a strictly earlier rename or source event in the same
  table. Count offsets in encoded items, starting at zero. Reject ranges
  that extend past the array or include a pair or another triple. Expand
  before reading tags, as a tag and its target can span a range boundary.
  Mappings inside `app` cannot use triples.
- The event `["fresh", i, j, x]` stands for
  `{"ev":"less","why":"fresh value","i":i,"j":j,"witness":x}`.
  All three indices refer to `vars`. The checker still validates the
  ordering witness against both nodes.
- An optional `clauses` array stores shared clause objects. A numeric
  `allInst.clause` indexes that array. Nested events in a source
  application use the enclosing log table.

**Shared terms in embedded modules.** A family in `node.variantSubsts`
or `eqs.unifiers`, including a family in the log table, can use the object
form. The table is local to that family. An entry is a term whose function
arguments are zero-based indices of earlier entries. Each row is one
substitution in store order. Each pair indexes a variable term and its
image. Restore the bindings in order, retaining empty rows. Sharing never
identifies the local scopes of two substitutions. Consumers MUST reject
forward references, missing terms and non-variable left sides.

### 1.5 Indices at a glance

| field | indexes into |
|---|---|
| `"log": k`, node `log` | `logs.entries` of the same file or record |
| `srcId` in a lemma file | `sources` |
| `srcId` in a source record | `refs` of that record |
| `caseId` | `cases` of the source record named by `srcId` |
| node `prunedOther[]` | the lemma file's `prunedOther` |
| `node.rule` | the rules record (`[class, index]`) |
| `rule.row` | the rules of `data/intruder_variants_dh.spthy`, in file order |
| `dropped[].k`, `from[]`, `split.k`, `eqs.k` | a listing of a disjunction (§7) |

---

## 2. Identifiers and implementation neutrality

Two conforming exporters can legitimately produce different certificates for
the same proof. Every identifier is therefore defined in one of two ways:

- as content (a digest);
- as a position in a list that the file itself writes, or whose order this
  section defines.

A conforming exporter MUST be **self-consistent**: every name is defined by
the event that introduces it, and every index points into a list the
consumer can reconstruct from the file.

### 2.1 Variables

A variable is `{"n": name, "i": idx, "s": sort}`.

- Its identity is the whole triple.
- `s` is one of `"msg"`, `"fresh"`, `"pub"`, `"node"`, `"nat"`.
- `n` and `i` come from the exporter's fresh-name supply (HS: `LTerm.hs`
  `freshLVar`), so implementations number variables differently.

What an exporter MUST guarantee:

- Every variable of a system was introduced on the path that leads to it,
  by exactly one of:
  - the lemma's formula;
  - a `new` list;
  - a `rename` image;
  - a `source` event's `inst` image.
- No event lists as `new` a variable that is a variable of the system at
  that point.
- A variable that left the system MAY be listed as new again. This happens
  after `rename`, `restrict` or a `del` from the substitution domain.

What a consumer MUST NOT assume:

- that indices are consecutive, small, or equal to Tamarin's;
- any relation between a name and Tamarin's printed output.

A consumer MUST treat names as opaque.

**Variable order.** Some lists are "in variable order". This is Tamarin's
`Ord LVar` (HS: `LTerm.hs` `instance Ord LVar`):

1. by `i`;
2. then by sort, in the order pub < fresh < msg < node < nat;
3. then by `n`.

The reference implementation uses the same order (RS:
`../tamarin-term/src/lterm.rs` `impl Ord for LVar`). Such lists are sets.
Their order is fixed only to make output deterministic, and a consumer
SHOULD NOT depend on it.

### 2.2 Disjunction ids

The equation store's pending disjunctions carry integer ids (HS:
`EqStore.hs` `SplitId`, `addDisj`).

- An id is defined by the event that announces the disjunction:
  - `eqs.later`;
  - `node.variantsId`;
  - `eqs.armDisj` and `split.armDisj`;
  - `disjImport`.
- An exporter MUST keep ids unique among the pending disjunctions at every
  point of a resolved log.
- The id −1 is reserved for a store that is false as a whole (HS:
  `EqStore.hs` `falseEqConstrConj`).
- A consumer MUST NOT assume that ids are consecutive or that they equal
  Tamarin's counter. Tamarin draws them from `eqsNextSplitId`, and the
  reference implementation does too, but announcement order is not
  normative.
- A `splitGoal` names a disjunction by its id.

### 2.3 Order of alternatives (unifiers, variants)

A disjunction is a set of substitutions. Tamarin keeps it as a Haskell
`Set` in the derived order of `LNSubstVFresh`. That order depends on
variable names (§2.1), so it is not reproducible across implementations.

The format therefore writes every list of alternatives in full where it first
appears: `eqs.unifiers` and `node.variantSubsts`. Every later index is
relative to a listing the consumer can track (§7).

- An exporter MAY order a first listing in any way.
- An exporter MUST make every index consistent with the listing it wrote.
- A consumer MUST NOT assume the order of a first listing.

### 2.4 Cases, case names and step numbers

- **Cases.** A node's `cases` appear in the order of their names (code-point
  order, like Tamarin's `Map CaseName`).
- **Case names** are the names Tamarin's printer gives:
  - `showRuleCaseName` (HS: `Rule.hs`);
  - `caseName` in `solveChain`, which uses `showFunSymName` and
    `showLitName`;
  - `case_<i>` of `solveDisjunction`;
  - `split`;
  - `empty_trace` and `non_empty_trace`;
  - a name joined by `_` for a source application;
  - the `distinguish` suffix `_case_<nn>` (HS: `S/ProofMethod.hs`
    `distinguish`).

  `showLitName` embeds a variable index, and `distinguish` numbers cases in
  unifier order. A consumer MUST therefore NOT expect equal case names
  from two implementations. It MUST match a case to its system through the
  case's `log`, never through its name.
- **Step ids.** `step.id` is an integer that is unique within a lemma file.
  The reference implementation numbers proof nodes in depth-first pre-order
  from 0 (RS: `s/cert/export.rs` `Tree::node`). A consumer MUST NOT assume that
  numbering.

### 2.5 Other implementation-defined choices

An exporter MAY choose any of the following, provided the result is valid.
A consumer MUST check what it receives, not expect a particular choice.

- **Order paths.** Wherever a witness or ground carries a path in the
  order relation, any valid path may be given. RS: `s/contradictions.rs`
  `find_path` picks a breadth-first shortest path.
- **First-found witnesses.** Any valid instance may be given for:
  - the `edge` and `at` of injective-fact witnesses;
  - the cycle of `cyclic`;
  - the redex of `non-normal terms`.
- **Order of lists.** These have no defined order:
  - `sources`, `refs`, `logs`;
  - `prunedOther`. RS sorts its entries by their JSON text after source
    references are resolved.
  - a node's `pruned`.
- **Arbitrary choices.** These are fixed by the exporter's solver:
  - `keep` of a `merge`;
  - which node of a merge group stays (`nodeMerge`);
  - the dropped/kept roles in `redundant`.

  For each, the event states the choice made. A consumer MUST follow it.

---

## 3. Encodings

### 3.1 Terms

| term | encoding |
|---|---|
| variable | `{"v": var}` |
| bound variable (in formulas) | `{"v": {"b": k}}`, de Bruijn index as in HS `LTerm.hs` `BVar` (`Bound k`) |
| constant | `{"c": name, "t": tag}`, `tag` ∈ `pub`, `fresh`, `node`, `nat`, `abbrev`, `skolem` |
| application | `{"f": symbol, "k": kind, "a": [term]}` |

`kind` is one of the following.

- `free`: a free symbol; `f` is its name.
- `list`: Tamarin's internal `LIST`, with `f` = `"list"`.
- `ac`: an AC symbol that the theory declares, with no unit and no rewrite
  rules.
- `ac-union`: multiset union, with `f` = `"union"`.
- `ac-builtin` or `c-builtin`: a built-in symbol.
  - `f` is Tamarin's constructor name (HS:
    `lib/term/src/Term/Term/FunctionSymbols.hs` `ACSym`/`CSym`):
    `Mult`, `Xor`, `NatPlus` or `EMap`.
  - RS: `s/cert/encode.rs` `fun_sym`.

The arguments of an AC application are flattened: there are at least two,
and none is an application of the same symbol. They appear in Tamarin's
term order.

### 3.2 Facts

A fact is `{"n": tag, "p": persistent, "a": [term]}`.

- `n` is Tamarin's fact tag name: the user's name, or `Fr`, `In`, `Out`,
  `KU`, `KD`, `Ded`, `Term`.
- Annotations are not written.

### 3.3 Substitutions

A substitution is `[{"v": var, "t": term}]`, with the bindings in variable
order of `v`.

### 3.4 Rules

A rule is
`{"name", "kind", "prems": [fact], "acts": [fact], "concs": [fact], "row"?}`.

`kind` is one of:

- `proto`;
- `freshRule` (Tamarin's `Fresh` rule);
- `constr:<f>` or `destr:<f>`;
- `coerce`, `irecv`, `isend`, `pub`, `fresh`;
- `unsupported:<…>` for an intruder rule outside the fragment.

`name` is the name as Tamarin prints the rule case (`showRuleCaseName`).

`row` appears only on rules of the rules record and on `node.rule`
instances, never on renamed instances. It is present when the rule is one
of Tamarin's Diffie-Hellman intruder variants. In that case `row` is the
rule's position in `data/intruder_variants_dh.spthy`, whose 45 `d_exp`
rules share one name.

- RS: `s/cert/encode.rs` `rule`, `rule_kind_name`, `dh_row`.
- The `<…>` of `unsupported:<…>` is RS-defined (a Rust debug name). It only
  ever contributes a reason (§9).

### 3.5 Rule references

`node.rule` refers to a rule of the rules record as `[class, index]`, where
`class` is `"protocol"`, `"construct"` or `"destruct"`. The rule is the
record's rule up to fact annotations (which are not written; Tamarin's
`annotatePrems` adds them to intruder rules when solving an action goal).
When the rule is not one of the record's rules, `node.rule` is the rule
written out (§3.4). A consumer must accept both forms.

RS: `s/cert/encode.rs` `rule_index`.

### 3.6 Positions and places

- A premise position is `p = [node, index]` and a conclusion position is
  `c = [node, index]`. Both indices are 0-based.
- A place in a node is one of:
  - `{"prem": fact, "arg": i}`, `{"conc": fact, "arg": i}` or
    `{"act": fact, "arg": i}`;
  - `{"newVar": i}`, the i-th variable that a rule introduces;
  - `{"prem": i}` or `{"conc": i}`, used in injective-fact witnesses.

### 3.7 Formulas and atoms

Formulas are Tamarin's guarded formulas (HS: `Guarded.hs`):

- `{"ato": atom}`;
- `{"disj": [formula]}`;
- `{"conj": [formula]}`;
- `{"q": "all"|"ex", "vars": [{"n", "s"}], "guards": [atom], "body": formula}`.

Atoms are one of:

- `{"action": fact, "at": term}`;
- `{"eq": [l, r]}`;
- `{"subterm": [l, r]}` for strict subterms, including numeric order;
- `{"less": [l, r]}` for time order;
- `{"last": term}`.

Syntactic atoms are outside the fragment and are written as
`{"unsupported": …}`. A subterm atom can be a guard even when solving a
subterm goal would require an unsupported step.

### 3.8 Goals

A goal is one of:

- `{"ev": "action", "fact", "at": var}`;
- `{"ev": "premise", "fact", "p"}`;
- `{"ev": "chain", "c", "p"}`;
- `{"ev": "disj", "f": {"disj": [formula]}}`;
- `{"ev": "splitGoal", "id"}`;
- `{"ev": "subterm", "small": term, "big": term}` for a natural-number split;
- `{"ev": "subterm", "small": term, "big": term, "arguments": [term]}`
  for a free constructor split.

For a `subterm` proof node, Lean checks that the current system entails
`small << big`. For a normal natural number `big`, it introduces
a fresh positive difference `d` and the equation `small %+ d = big`.
For a message variable it first introduces a natural representative
`x` with `small = x` and uses `x %+ d = big`. The subsequent proof
steps must discharge the resulting obligations.

For a normal free constructor application, `arguments` records its distinct
arguments in the solver's branch order. Lean checks that every argument is
covered. For each argument `a`, replay must prove both the case `small << a`
and the case `small = a`. The strict cases precede the equality cases.
Other subterm goals are written as `unsupported`.

### 3.9 Order steps and paths

An order step is
`{"from": node, "to": node, "by": [{"less": reason} | {"edge": [c, p]} | {"chain": [c, p]}]}`.
It lists every reason the system has for `from < to`:

- `less`: a less atom;
- `edge`: an edge;
- `chain`: an unsolved chain.

This matches Tamarin's `rawLessRel` (HS: `Sys.hs`).

A path is a list of steps in which each step's `to` is the next step's
`from`. The reason strings are Tamarin's `show` of `Reason` (HS:
`lib/theory/src/Theory/Constraint/System/Constraints.hs`): `formula`, `injective facts`, `fresh value`,
`adversary`, `normal form condition`.

### 3.10 inTrace

`inTrace` states why a node is in the trace (HS: `Sys.hs` `isInTrace`). It
is one of:

- `{"node": i}`: a node of the graph;
- `"last"`;
- `{"action": fact}`: the time of an unsolved action goal.

---

## 4. Proof nodes

An inner node has this shape:

```
{"method", "goal", "srcId", "log", "cases": [{"name", "proof": node}],
 "pruned": [pruned], "staleGoal"?, "prunedOther"?: [int]}
```

A leaf (a contradiction) has this shape:

```
{"method", "goal": null, "log", "cases": [], "pruned": [],
 "witness", "unsupported"?}
```

The fields are as follows.

- **`method`** is the method as Tamarin prints it (HS: `S/ProofMethod.hs`
  `prettyProofMethod`). For a leaf this is `contradiction /* <kind> */`. A
  leaf always names its kind, which is the first contradiction that
  `contradictions` reports (HS: `S/Contradictions.hs`).
- **`goal`** is the goal solved, or `null` for any method other than
  `solve`.
- **`log`** is the log of the parent's step that leads to this case.
  - It is an index into `logs` (at the root, of a log without events).
  - It begins with `{"ev": "step", "id"}`.
  - Solver state continues from the parent's own log.
- **`srcId`** is the source the step applied, or `null` if it applied none.
  - A step applies at most one source.
  - A leaf has no `srcId`.
  - HS: `S/ProofMethod.hs` `execProofMethod` (`solve`, `solveWithSource`).
- **`pruned`** holds the branches of this node's own step that the solver
  dropped (§5).
- **`prunedOther`** is present when the step applied a source with cases
  that did not fit the goal. It holds the indices of those cases' entries in
  the file's `prunedOther`.

Each step is Tamarin's `execProofMethod`:

1. the method runs, then `simplifySystem`;
2. every resulting system is cleaned up (`cleanup`): renamed with
   `renamePrecise`, and the store's substitution emptied;
3. redundant cases are removed (`removeRedundantCases`);
4. the cases are named (`distinguish`).

Every case log therefore ends with `subst` and then `rename` (§6.4).

RS: `s/proof_method.rs` `exec_proof_method`, `s/cert/export.rs` `Tree::node`.

**staleGoal** is `{"nodeFact", "merge": {"ids", "disj", "pending"} | null}`.
It appears when a premise goal is solved whose fact differs from the node's
current premise.

- This happens after a node merge (`nodeMerge`) whose rule equations were
  left to a split. The goal belongs to the instance that was not kept.
- `nodeFact` is the premise as the system holds it.
- `merge` describes the last such merge:
  - `ids`: its node ids;
  - `disj`: the `later` disjunction;
  - `pending`: whether that disjunction is still pending.
- Tamarin behaves the same way (HS: `S/Reduction.hs` `setNodes`,
  `substNodeIds`).
- RS: `s/cert/export.rs` `stale_goal`.

---

## 5. Pruned entries

A pruned entry records one or more branches the solver dropped. A chain
marker can stand for several candidates at the same goal.

```
{"why", "log": k, "srcId"?, "caseId"?, ...}
```

`srcId` and `caseId` occur together. They identify the applied source
case. The location of the entry determines the extent of its log.

| Place | Source and case | Log contents |
|---|---|---|
| A node's `pruned` | Last applied case, if any | Step up to the drop |
| `prunedOther` | Required | Events after the case's log, as in `app` |
| Source record, failed application | Required | Events after the case's log, as in `app` |
| Source record, own branch | Absent | Generic goal's `solveGoal` through the drop or the chain marker's `solveGoal` |

The values of `why`, with the solver rule each stands for:

- **`eqStore`**: the equation store refutes the branch.
  - The log ends with a dead `eqs` or `split` (§7). The problem it states
    was posed by the event before it.
  - Alternatively the entry has **`clash`** and no dead `eqs`:
    `{"rules": [l, r]}` or `{"facts": [l, r]}`, the first equation whose
    sides differ in shape. The rules differ in rule, or their fact lists
    differ in length; or the facts differ in tag or arity.
    Standalone Lean modules use `"clash":true` instead of copying both sides
    (an exporter option, §1). This marker guides reconstruction. The checker still has to establish
    the contradiction from the current system.
  - HS: `S/Reduction.hs` `solveRuleEqs`, `solveFactEqs`, `solveListEqs`,
    `noContradictoryEqStore`; `Disj.hs` `contradictoryIf`.
  - RS: `s/reduction.rs` `solve_term_eqs_ac`, `solve_fact_eqs`,
    `solve_rule_eqs`; `s/cert/log.rs` `CertLog::note_clash`.
- **`unifier`**: one unifier of a fork is refuted while another survives.
  The log ends with that unifier's dead `eqs`. RS: `s/reduction.rs`
  `solve_term_eqs_ac`.
- **`split`**: one alternative of a split goal is refuted while another
  survives. HS: `S/Goals.hs` `solveSplit`. RS: `s/reduction.rs`
  `solve_split_goal`.
- **`edgeIndex`**: two edges clash.
  - Either two edges enter one premise from different conclusion indices,
    or two leave one linear conclusion into different premise indices.
  - The `mergeEdges` event before the drop lists the clashing pairs.
  - `witness` is the first clash, `[[c, p], [c', p']]`.
  - HS: `S/Simplify.hs` `enforceEdgeUniqueness`. RS: `s/simplify.rs`
    `enforce_edge_uniqueness_pass`.
- **`system`**: the precomputation, or an application of a source, drops a
  branch with a contradiction.
  - Fields: `method`, `witness` and `unsupported`?, as a leaf has them (§8).
  - HS: `S/Sources.hs` `solveAllSafeGoals` (`contradictoryIf
    (contradictorySystem …)`). RS: `s/sources.rs` `solve_all_safe_goals`.
- **`redundant`**: the system equals a kept one, up to renaming the
  variables that are not the goal's. This only happens in theories with
  multisets or bilinear pairing.
  - Fields: `{"keep", "renaming": [[dropped, kept]], "compared"}`.
  - `keep` is one of:
    - the `caseId` of the kept case (precompute);
    - the kept `refinedIdx` (apply);
    - the case name (node);
    - `null`.
  - `compared` is one of:
    - `stepEnd`: after a step's `rename`;
    - `passEnd`: at the end of a saturation pass;
    - `refineEnd`: at the end of an `app`.
  - `renaming` maps the dropped system's variables to the kept one's,
    omitting identities.
  - HS: `S/Sources.hs` `removeRedundantCases`. RS: `s/sources.rs`
    `remove_redundant_cases`, `prune_redundant`.
- In a standalone Lean module, a source can omit an immediate failed
  premise candidate when another log records the same occurrence of
  the goal (an exporter option, §1). The omitted connection has one edge and no unifier. The
  checker still checks all omitted rule conclusions for that premise.
  Applications of a source keep their records.
- **`deadChain`** groups immediate unification failures at a chain goal
  during source precomputation. The log ends at that chain's `solveGoal`.
  - Each omitted branch tries the direct edge or one destructor extension.
    Its single edge fails immediately with a dead `eqs` event, reason
    `noUnifier` and an empty list of unifiers.
  - The exporter MAY share one marker for failures with the same log
    prefix through that `solveGoal`. It keeps explicit branches for splits,
    disjunction changes, and failures during source application.
  - See HS `S/Goals.hs` `solveChain`, RS `s/reduction.rs` `solve_chain_goal`
    and `s/cert/log.rs` `ChainStage`, `CertLog::prune_with`.
- **`forbiddenEdge`**, **`illegalCoerce`**, **`openChain`** identify a
  filter that dropped one or more candidates at a chain goal before they
  became cases. The log ends at the chain's `solveGoal`.
  - An exporter MAY include `candidate` and `witness` together for
    diagnostics; this exporter writes neither.
  - The optional `candidate` takes one of these forms.
    - `{"edge": [c, p]}`;
    - `{"rule": rule, "c", "prem": 0}` (the rule written out, §3.4);
    - `{"extensions": c}`.
  - The optional `witness` depends on the filter.
    - `forbiddenEdge`: `{"clause", "c", "p"}`, where `clause` is one of
      `dExp`, `dPmult`, `dPmultEmap`, `lastApplication`, `ndc`. HS:
      `S/Goals.hs` `solveChain`, local `forbiddenEdge`.
    - `illegalCoerce`: `{"term", "shape": "pair"|"inverse"|"product"}`. HS:
      `solveChain`, local `illegalCoerce`.
    - `openChain`: `{"term"}`, the message variable that is never extended.
      HS: `solveChain`, `contradictoryIf (isMsgVar m)`.
  - RS: `s/reduction.rs` `solve_chain_goal`.
- **`noRule`**: a premise or action goal has no candidate rule at all.
  - `witness` is `{"fact", "among": "conclusions"|"actions"|"nodeActions"}`.
  - `log` ends either at the goal's `solveGoal`, or at the `chain` goal
    event after a `kdPremise`, for the `Out` premise of the new `irecv`
    node.
  - HS: `S/Goals.hs` `solvePremise`, `solveAction` (`disjunctionOfList`
    of an empty list). RS: `s/reduction.rs` `cert_no_rule`.

A consumer MUST check the direct edge and every rule of `rules.destruct`,
or every component at a multiset union (`chainUnion`). It reconstructs the
candidates from the system at the chain's `solveGoal`. For each candidate
without an explicit branch the consumer MUST establish that a filter
applies or that the edge has no unifier. Neither a marker nor its optional
diagnostic fields justify discarding a candidate on their own.

Candidates whose tag or arity cannot unify are skipped silently. This holds
for premise, action and chain candidates alike.

---

## 6. Events

Every event is `{"ev": name, …}`. The subsections below group the events
by solver rule.

### 6.1 Step structure

**`step`**: `{"id"}`
- The first event of every step's log.
- RS: `s/cert/log.rs` `CertLog::reset`.

**`solveGoal`**: `{"goal"}`
- The solver starts on `goal`.
- It is preceded by an `eqDisj` whenever the store changed.
- HS: `S/Goals.hs` `solveGoal`. RS: `s/reduction.rs` `cert_solve_goal`.

Goal events: `action`, `premise`, `chain`, `disj`, `splitGoal` (§3.8)
- Written when a goal is inserted.
- HS: `S/Reduction.hs` `insertGoal`, `insertChain`.
- RS: `s/reduction.rs` `insert_goal_with_loop_flag`.

**`unsupported`**: `{"what", …}`
- Something outside the fragment (§9).

### 6.2 Graph construction

**`node`**: `{"id", "inst": rule, "new": [var], "rule": ruleRef, "variantsId": int|null, "variantSubsts": family|null}`
- Node `id` is labelled with `inst`, a fresh instance of a rule of the rules
  record (HS: `Rule.hs` `someRuleACInst`).
- `inst` has variables in place of the subterms that variants can rewrite.
- `new` is a set: the variables of `inst`, plus `id` when the solver drew
  it.
- `variantSubsts` is the rule's variants as a disjunction over `inst`'s
  variables. It is `null` for a rule without variants. It is the first
  listing of disjunction `variantsId`.
- After this event come:
  - the `eqSimp` events of the store with the new disjunction;
  - an `eqDisj`;
  - the `exploit*` events of the node's premises.
- HS: `S/Reduction.hs` `labelNodeId`, `solveRuleConstraints`; `EqStore.hs`
  `addRuleVariants`.
- RS: `s/reduction.rs` `label_node_id`, `cert_node_event`,
  `solve_rule_constraints`.

**`edges`**: `{"edges": [[c, p]]}`
- The edges are inserted, and their facts are equated by the `eqs` that
  follows.
- HS: `S/Reduction.hs` `insertEdges`.
- RS: `s/reduction.rs` `insert_edge_with_facts`.

**`premCase`**: `{"c", "p"}`
- Premise `p` is solved from conclusion `c` of a new node.
- It follows the `node` event.
- HS: `S/Goals.hs` `solvePremise`; `S/Reduction.hs` `insertFreshNodeConc`.
- RS: `s/reduction.rs` `solve_premise_goal_inner`.

**`kdPremise`**: `{"p", "vl", "t", "new": [vl, t]}`
- A `KD` premise gets a new `irecv` node `vl` with message `t`.
- The chain goal `(vl,0) ~~> p` follows, then the solving of `Out(t)`.
- HS: `S/Goals.hs` `solvePremise` (`isKDFact` arm).
- RS: `s/reduction.rs` `solve_premise_goal_inner`.

**`actCase`**: `{"act", "id"}`
- An action goal at an unlabelled node is solved by action `act` of the
  `node` just labelled.
- HS: `S/Goals.hs` `solveAction`. RS: `s/reduction.rs` `solve_action_goal`.

**`actAtCase`**: `{"act"}`
- An action goal at a labelled node is solved by its action `act`.
- HS and RS: as for `actCase`.

**`chainDirect`**: `{"c", "p"}`
- The direct-edge case of a chain.
- HS: `S/Goals.hs` `solveChain`. RS: `s/reduction.rs` `solve_chain_goal`.

**`chainExt`**: `{"c", "p", "j"}`
- The chain is extended by the destructor node `j`.
- It is followed by:
  - the edge into `(j,0)`;
  - the premise marked as solved;
  - the chain `(j,0) ~~> p`.
- HS: `solveChain` (`extendAndMark`). RS: as for `chainDirect`.

**`chainUnion`**: `{"c", "p", "j", "new": [j], "k", "args", "prems", "concs"}`
- The chain starts at `KD(t1 ++ … ++ tn)`, and node `j` is
  `mkDUnionRule args t_k`.
- HS: `solveChain` (union arm); `IntruderRules.hs` `mkDUnionRule`.
- RS: `s/reduction.rs` `solve_chain_goal`.

**`exploitFr`**: `{"id", "j", "prem", "new"}`
- The `Fr` premise gets a fresh-rule node `j`.
- `new` also holds `~n` when the term is not a fresh variable or name; an
  `eqs` then narrows the term to `~n`.
- HS: `S/Reduction.hs` `labelNodeId` (local `exploitPrem`).
- RS: `s/reduction.rs` `exploit_prems`, `add_fresh_supplier_for`.

**`exploitIn`**: `{"id", "j", "prem", "new"}`
- The `In` premise gets an `isend` node `j`.
- HS and RS: as for `exploitFr`.

**`exploitKU`**: `{"id", "prem", "vk", "new"}`
- The `KU` premise gets a `KU` action at the new node `vk`, together with
  `vk < id` (adversary).
- HS and RS: as for `exploitFr`.

**`requiresKU`**: `{"id", "vk", "t", "new": [vk]}`
- An action needs the intruder to know `t`, so the solver adds a `KU(t)`
  action at a new node `vk`, ordered before `id`. For a multiset union
  or DH product, `t` can be a proper group of operands modulo AC.
- HS: `S/Reduction.hs` `insertAction`.
- RS: `s/reduction.rs` `require_ku_before`.

**`nodeMerge`**: `{"ids": [var]}`
- Nodes with equal ids after substitution are merged.
- The rule equations follow as `eqs`, often with `later`.
- `ids` are in variable order.
- HS: `S/Reduction.hs` `substNodeIds`, `setNodes`.
- RS: `s/reduction.rs` `subst_node_ids`.

**`last`**: `{"node", "was"}`
- The atom `last(node)` is inserted.
- If `was` is another node, the `eqs` of `node = was` follows.
- HS: `S/Reduction.hs` `insertLast`. RS: `s/reduction.rs` `insert_last`.

**`disjCase`**: `{"f": {"disj"}, "i"}`
- Disjunct `i` (1-based) of a disjunction goal is chosen.
- HS: `S/Goals.hs` `solveDisjunction`. RS: `s/reduction.rs`
  `solve_disj_goal`.

### 6.3 Equations

**`eqs`** is one unification problem; see §7. It has these fields:
`{"eqs", "posed", "free", "unifiers", "k"? | "later"?, "armDisj"?,
"chosen"?, "matcher"?, "permuted"?, "permutes"?, "swap"?, "dead"?,
"reason"?, "disj"?, …}`

- HS: `S/Reduction.hs` `solveTermEqs`; `EqStore.hs` `addEqs`,
  `performSplit`, `removePermutations`; `Unification.hs`
  `unifyLNTermFactored`.
- RS: `s/reduction.rs` `solve_term_eqs_ac`; `eqstore.rs` `add_eqs`,
  `perform_split`, `remove_permutations`.

**`eqSimp`** is one firing of a store simplification; see §7.
- HS: `EqStore.hs` `simp`, `simp1` and the rules it runs.
- RS: `s/reduction.rs` `cert_simp_events`; `eqstore.rs`
  `apply_eq_store_traced`.

**`eqDisj`** and **`disjImport`**: see §7.
- HS for `disjImport`: `S/Reduction.hs` `conjoinSystem` (`mapAccumL
  addDisj`).
- RS: `s/cert/log.rs` `CertLog::sync_disj`; `s/reduction.rs`
  `conjoin_system_tail`.

**`split`**: `{"id", "k", "armDisj", "subst"?, "dead"?, …}`
- A split goal is solved, and `k` is the alternative of this branch (§7).
- `subst` lists the store's bindings after the split (after the `eqSimp`
  events that follow) that are new or that changed relative to before it.
- HS: `S/Goals.hs` `solveSplit`; `EqStore.hs` `performSplit`.
- RS: `s/reduction.rs` `solve_split_goal`.

### 6.4 Applying the store: `subst`, `rename`

**`subst`**: `{"ev": "subst", "add"?: [var], "del"?: [var]}`
- The store's substitution is applied to the system at this point.
- `add` and `del` give the change of its domain since the previous `subst`
  of the same log (§1.4). Both are in variable order.
- The images are not written. A consumer computes them from its own copy
  of the store, which the `eqs`, `eqSimp` and `split` events determine.
- A `subst` event is written at these points:
  - at the start of every application of a non-empty store to the system;
  - again whenever the applied substitution changes within one application
    (`nodeMerge` rounds);
  - unconditionally at the end of a step, before `rename`.
- HS: `S/Reduction.hs` `substSystem`, `substNodeIds`; `S/ProofMethod.hs`
  `cleanup`.
- RS: `s/reduction.rs` `subst_system_once`; `s/cert/log.rs`
  `CertLog::subst_applied`; `s/rename_precise.rs`.

**`rename`**: `{"map": [[from, to]], "eliminated": [var]}`
- The system's variables are renamed.
- `eliminated` lists the variables of `map` that are in the domain of the
  store's substitution. They occur nowhere else, and the store forgets
  them.
- This event appears in two places:
  - At the end of every proof step, where it is Tamarin's
    `renamePrecise` in `cleanup`, after which the store's substitution is
    empty.
  - At the start of an `app`, where it renames the stored case away from
    the goal.
- `map` is in variable order of `from`.
- HS: `LTerm.hs` `renamePrecise`; `S/ProofMethod.hs` `cleanup`;
  `S/Sources.hs` `matchToGoal` (`rename`).
- RS: `s/rename_precise.rs` `rename_precise_system`; `s/cert/encode.rs`
  `rename_event`; `s/sources.rs` `rename_system_by`.

### 6.5 Sources

**`restrict`**: `{"dropped": [var]}`
- The store's substitution is restricted to the variables of the source's
  goal.
- This happens at the end of every pass, and at the end of an `app`.
- The dropped variables leave the system.
- No event is written when nothing is dropped.
- HS: `S/Sources.hs` `refineSource` (`restrict stableVars`).
- RS: `s/sources.rs` `restrict_eq_store_to_stable_vars`.

**`source`**: `{"srcId", "caseId", "refinedIdx", "goal", "inst": [[from, to]], "app": [event], "new": [var]}`
- Case `caseId` of source `srcId` is applied to `goal`.
- `app` holds the events of its refinement, inline. They continue the
  case's log:
  1. an `eqDisj`, then a `rename` of the case's variables away from the
     goal;
  2. the `eqs` of the generic goal against the goal;
  3. `subst`, and possibly `restrict`.
- `refinedIdx` is the position of the refined case among the survivors of
  this application.
- `inst` is the instantiation of the refined case's variables (Tamarin's
  `someInst`).
- `new` is a set: the variables of the instantiated case that are not
  variables of the system.
- The events after `source` conjoin the case with the system: `disjImport`,
  `less` with `fromCase`, the goal events, and so on.
- HS: `S/Sources.hs` `applySource`, `matchToGoal`; `LTerm.hs` `someInst`;
  `S/Reduction.hs` `conjoinSystem`.
- RS: `s/sources.rs` `apply_source`, `refine_source_case`.

### 6.6 Order

**`less`**: `{"i", "j", "why", "witness"?, "fromCase"?: true}`
- The less atom `i < j` is inserted with reason `why`.
- It is written only when the insertion changes the store: either the atom
  is new, or it has a new reason.
- `fromCase` marks an atom that a source case's conjunction brings in.
- The sources of these atoms:
  - adversary: `exploitKU`, `requiresKU`, or an existing KU action for
    a proper part. In the last case there is no fresh node in the log.
    Lean derives the order by constructor decomposition and KU uniqueness.
  - formula: an `fatom`;
  - fresh value: HS `S/Simplify.hs` `freshOrdering`;
  - normal form condition: `exploitUniqueMsgOrder`;
  - injective facts: `addNonInjectiveFactInstances`, and from monotonicity
    `simpInjectiveFactEqMon`.
- HS: `S/Reduction.hs` `insertLess`.
- RS: `s/reduction.rs` `insert_less_witnessed`, `cert_less_event`;
  `s/simplify.rs` `enforce_fresh_ordering_pass`,
  `exploit_unique_msg_order`, `non_injective_fact_instances_pairs`,
  `simp_injective_fact_eq_mon_pass`.
- `witness` (written for the reasons below unless `fromCase`) says why
  the ordering holds; order paths between nodes are not written (a
  consumer finds them in the system: edges and `less` atoms, Tamarin's
  `alwaysBefore`):
  - fresh value: `{"supplier", "fresh": var, "at": {"place", "contains"}}`
    records the supplier `i`, its fresh variable and the term containing it
    at `j`. For a direct occurrence of the variable itself, a standalone
    module MAY give just the variable as `witness`. The checker verifies
    that the variable occurs at node `j`. A route instead uses
    `{"supplier", "route": [node], "fresh": var}` for the nodes from the
    supplier to `i` that pass the fresh value on;
  - normal form condition: `{"term", "kd": [node, conc], "ku": node}`
    (the message `term` of the `KD` conclusion `conc` of the first node
    and of a `KU` action of the node `ku`);
  - injective facts, from a non-injective instance:
    `{"case": "jk"|"ij", "edge": [i, c, k], "edgePrem", "j", "place"}`
    (the edge `(i, c) -> (k, edgePrem)` of the injective fact, the node
    `j` with an instance of the same tag at `place`); case `jk` (Tamarin's
    `checkRuleJK`) is the atom `j < i`, case `ij` (`checkRuleIJ`) the atom
    `k < j`;
  - injective facts, from monotonicity: `{"case": "smaller"|"notSmaller",
    "behaviour", "nodes": [a, b], "prems": [p, q], "arg", "width"}`: the
    position is in the right-nested pair of `width` leaves at argument
    `arg` of the premises `p` of `a` and `q` of `b`.
  HS: `S/Simplify.hs` `freshOrdering`, `exploitUniqueMsgOrder`,
  `addNonInjectiveFactInstances`, `simpInjectiveFactEqMon`.

### 6.7 Uniqueness (simplifier)

**`merge`**: `{"keep", "remove": [var], "why": "fresh"|"ku"|"kd", "term"?}`
- The nodes in `remove` are equated with `keep`:
  - `fresh`: identical `Fresh` instances;
  - `ku`: `KU` actions of the same `term`, whose facts the following `eqs`
    equates;
  - `kd`: `KD` conclusions of the same `term`, whose rules are equated.
- HS: `S/Simplify.hs` `enforceNodeUniqueness`.
- RS: `s/simplify.rs` `cert_merge`, `merge_candidates`.

**`mergeEdges`**: `{"eqs": [[a, b]], "edges": [[[c, p], [c', p']]]}`
- Edge uniqueness equates the nodes of each pair, and the edge pair behind
  each node pair is listed.
- HS: `S/Simplify.hs` `enforceEdgeUniqueness`.
- RS: `s/simplify.rs` `enforce_edge_uniqueness_pass`, `cert_merge_edges`.

**`lastInjMerge`**: `{"cands": [{"i", "j", "k", "edge": [c, p], "at"}], "ordered": path|null, "eqs": [[j, k]]|null}`
- Each candidate names `k`, the last node, together with an edge from `i`
  that carries an injective fact, and the fact of `j` that shares its tag
  and first term.
- If some candidate has `j` and `k` ordered, `ordered` is that path and the
  system is contradictory.
- Otherwise the `eqs` are solved by the `eqs` events that follow.
- HS: `S/Simplify.hs` `mergeLastInjectiveFactNodes`.
- RS: `s/simplify.rs` `merge_last_injective_fact_nodes`,
  `cert_last_inj_merge`.

### 6.8 Formulas

The formula events are emitted by `insertFormula` (HS: `S/Reduction.hs`
`insertFormula`; RS: `s/reduction.rs` `insert_formula_inner`). No event is
written for a formula already in `formulas` or `solvedFormulas`.

- **`fconj`** `{"f"}`: splits a conjunction.
- **`fdisj`** `{"f"}`: stores a disjunction as a goal. When `f` is the
  empty disjunction (false) it ends the branch (§8, `from formulas`).
- **`fatom`** `{"f"}`: inserts an atom (`insertAtom`).
- **`fall`** `{"f"}`: stores a universal. The one exception is a negated
  subterm `¬(s ⊏ b)`: it goes to the subterm store as a negative entry (HS
  `insertNegSubterm`) and not to `formulas`.
- **`fnegLess`** `{"f"}`: `¬(i < j)` becomes `j < i ∨ i = j`.
- **`fnegNodeEq`** `{"f"}`: `¬(i = j)` becomes `i < j ∨ j < i`.
- **`fnegLast`** `{"f", "last", "fresh", "new"}`: `¬last(i)` becomes
  `last < i ∨ i < last`. When `fresh` is set, `last` is drawn new (HS
  `freshLVar "last"`).
- **`fex`** `{"f", "vars", "new", "opened"}`: opens an existential.
  `opened` is the conjunction (`gconj`) that the following `fconj` splits.
  HS: `Guarded.hs` `gconj`.
- **`subtermInferences`** `{"distinct": [[l, r]], "equal": [[l, r]]}`.
  The two lists record disequalities and equalities inferred from the
  subterm store. Lean checks each pair against the current system, in
  order, starting with the disequalities. For example, if `x << box(y)`
  and `not (x << y)`, the only remaining possibility for the unary
  constructor is `x = y`. For numeric terms, Lean translates the normal positive
  and negated comparisons into integer bounds on positive counters.
  It checks equality by ruling out both strict directions. Each elimination
  combines opposite bounds and rounds inward using the coefficient gcd.
  Other forms of store inference are marked
  `unsupported`.

A formula implied by the monotonicity of an injective fact carries a ground
on its `fatom` or `fall`. The ground is `"why": "injective facts"` with
`"witness": {"case": "constant"|"sameTerm"|"comparable", "behaviour", "nodes", "prems", "arg", "width"}`
(as for a less atom, §6.6).

- `behaviour` is a constructor name of Tamarin's `MonotonicBehaviour` (HS:
  `InjFacts.hs`).
- When one pair of premises gives both `comparable` and `sameTerm`, the
  Lean export records `comparable` first. Its inequality needs the two
  original premise positions, which can differ even when `sameTerm`
  equates the nodes.
- HS: `S/Simplify.hs` `simpInjectiveFactEqMon`; `InjFacts.hs`
  `trimmedPairTerms`.
- RS: `s/simplify.rs` `simp_injective_fact_eq_mon_derive`.

**`allInst`**: `{"clause", "store": "formulas"|"lemmas", "inst": [term], "guards": [{"node", "act"}|{"goal": i}|null], "implied"?, "instance"?}`
- `implied` is an instance of the universal `clause`. When `instance` is
  absent, Lean can reconstruct `implied` from `clause` and `inst`.
- `inst` holds the images of the bound variables, in binder order.
- `guards` gives, for each guard, the action that matched it.
- `instance` is the instance before `normaliseStoredFormula`, present when
  it differs.
- HS: `S/Simplify.hs` `insertImpliedFormulas`; `Sys.hs`
  `impliedFormulas`; `Guarded.hs` `normaliseStoredFormula`.
- RS: `s/simplify.rs` `insert_implied_formulas_pass`; `s/reduction.rs`
  `insert_formulas_announced`.

**`evalAtoms`**: `{"f", "f2", "byLast"?: true}`
- The stored formula `f` simplifies to `f2` under the atoms the system
  decides.
- `byLast` is set when some atom was decided by the last node. That covers
  these rules: `i < j` with `i` last; `i < j` with `j` last and the rules
  not unifiable; `last(i)` with `i` the last node; a node after `i`; the
  rules of `i` and of the last node not unifiable.
- HS: `S/Simplify.hs` `evalFormulaAtoms`, `partialAtomValuation`,
  `reduceFormulas`.
- RS: `s/simplify.rs` `apply_formula_atom_changes`, `atom_valuation_why`.

**`formulaNorm`**: `{"store", "f", "f2"}`
- Applying the store's substitution to the stored formula `f` gives `f2`,
  normalised.
- HS: `S/Reduction.hs` `substSystem` (`substFormulas`, …); `Guarded.hs`
  `normaliseStoredFormula`.
- RS: `s/reduction.rs` `subst_stored_formulas`.

### 6.9 Induction

**`induction`**: `{"case": "empty_trace"|"non_empty_trace", "f", "neg", "ih"?}`
- This is the first event after `step` in each case of an induction.
- `neg` is the formula being inducted over.
- `f` is the formula of the case:
  - for `empty_trace`, `true` or `false`;
  - for `non_empty_trace`, `gconj` of `neg` and `ih`.
- HS: `Guarded.hs` `ginduct`, `toInductionHypothesis`; `S/ProofMethod.hs`
  `execProofMethod` (`Induction`).
- RS: `s/proof_method.rs` `exec_proof_method`.

**`restrictions`** (header): `[{"name", "safety"}]` lists the theory's
restrictions in order.
- `safety` holds for those kept as lemmas; HS: `Guarded.hs`
  `isSafetyFormula`.
- The others are conjoined into the formula; HS: `Sys.hs`
  `formulaToSystem`.

---

## 7. The equation store protocol

The consumer keeps its own model of the store. That model has a
substitution and a list of pending disjunctions. Each disjunction has an id
and a *listing*: its alternatives, indexed 0.. .

**Listings.** A listing is created or updated as follows.

- **Created.**
  - `node` creates the listing of `variantsId` from `variantSubsts`.
  - `eqs` with `later` creates the listing of `later` from `unifiers`.
  - `disjImport` `{"ids": [[caseId, id]]}` copies the case's disjunction
    `caseId`, as it stood at the end of the case's log, under the new id.
  - `armDisj` of a fork or split creates a one-member listing:
    alternative `k`.
- **Updated** by each `eqSimp` on its `id`. After the firing, position `m`
  holds an alternative derived from position `from[m]` before it.
- **Re-ordered** by `eqDisj` `{"conj": [{"id", "from"?}]}`.
  - `eqDisj` lists the pending disjunctions whenever they differ from the
    last `eqDisj` of the log.
  - For a listed disjunction, `from[m]` is the index of member `m` in its
    previous listing. This records the store re-sorting after a `rename` or
    `source` instantiation.
  - An entry without `from` is a first listing.
  - `eqDisj` is written in these places:
    - before `solveGoal`, `eqs`, `split`, and a `node` with variants,
      whenever the store changed;
    - after the `eqSimp` events of an `eqs`, `split` or `node`.

Listing state carries over in these cases:

- from a step to the steps below it;
- from a step's log to its `pruned` entries;
- from a source case's log to `app` and to that case's `apply` entries.

A `pruned` log repeats no snapshot.

**Groups.** Members that share a `from` value form a group. Groups arise
from `apply` with several unifiers. The format does not order the members of a
group, so a consumer MUST treat a group as the set of the unifiers of its
source alternative. Where an event selects one member, the event's own
bindings identify it, and the index MUST be consistent with them:

- for `eqs`: `chosen` and `matcher`;
- for `split`: `subst`.

**`eqs`** fields:

- `eqs`: the pairs `[l, r]` as posed, without the trivial ones. When none
  remain, no event is written.
- `posed`: the same pairs under the store's substitution.
- In a standalone module `posedVars` replaces both fields. Its entries
  are the distinct variables of the substituted pairs. The builder
  reconstructs the equations from the proof step and uses this domain
  to distinguish the input variables from fresh unifier variables.
  This shorthand applies only to events with `"ev":"eqs"`. Other events
  that use a field named `eqs` still carry their equation pairs.
- `free`: the most general unifier of `posed` read syntactically, stopping
  at AC symbols, or `null` if that already fails (HS:
  `unifyLNTermFactored`).
- `unifiers`: the complete set of unifiers of the rest, modulo the theory.
  - `[[]]` means there is no residual problem, and `[]` means there is no
    unifier.
  - Unifier `k` of `posed` is `free` followed by `unifiers[k]`.
  - Range variables that are not problem variables are local to their
    unifier.
  - It is `null` outside the store detail (§9).
- One of:
  - `k`: this branch's unifier;
  - `later`: the solver did not choose (`SplitLater`). The unifiers become
    a pending disjunction with id `later`, and a `splitGoal` is added. Node
    merges do this.
  - neither: the problem has no unifier.
- `armDisj` is present on a fork, that is, `k` with more than one
  alternative. Alternative `k` becomes a one-member disjunction with this
  id, and the following `eqSimp` (`singleton`, or `minimize` if refuted)
  names it. The id is the same in every branch of the fork.
- `chosen`: the store's bindings for the variables of `posed` after the
  step and its `eqSimp` events. That is unifier `k`, under the names it
  takes in the system.
- `matcher`: the bindings of unifier `k`'s local variables under which it
  yields `chosen`, modulo AC/C. It is `null` if the exporter's matcher found
  none.
- `permuted`, `permutes`, `swap` describe unifiers that Tamarin's
  `removePermutations` drops, for an AC constructor's premise pair `swap`.
  - `permuted` lists the dropped indices.
  - `permutes` holds `[{"k", "of", "by": "swap"|"swapUpToRenaming"|"upToRenaming", "renaming"?}]`.
  - HS: `EqStore.hs` `removePermutations`; `S/Goals.hs` `solveAction`
    (`ACConstructor`).

**Forks.** With several live unifiers the system forks.

- Each branch's log is the shared prefix, followed by its own `eqs` event
  (same `eqs`, `posed` and `unifiers`; its own `k`, `chosen` and
  `matcher`).
- The arms are enumerated in Tamarin's `orderedSubsts` order (HS:
  `EqStore.hs`), but `k` is always the index in the listing.
- A branch the store refutes while another lives becomes a `pruned` entry
  with `why` = `unifier`.
- If every branch dies, the last one stays in the log and the others become
  `unifier` entries.

**Dead.** `"dead": true` marks a refuted branch. It comes with these
fields:

- `reason`, one of:
  - `noUnifier`;
  - `emptyDisj`;
  - `nonNormal`;
  - the `why` of the last dropped alternative.
- `disj`: the disjunction that became empty.

The `eqSimp` events of the refutation follow, and they end the log.

**`eqSimp`** `{"id", "rule", "factor": subst|null, "dropped": [{"k", "why"}], "from": [int], "new": [var], "kept"?: [int]|0}`

This is one firing, in firing order. The firings run in the order of
Tamarin's `simp1`, which repeats until no rule fires:

1. `minimize`;
2. `removeRenamings`;
3. `emptyDisj`;
4. `singleton`;
5. `abstractSortedVar`;
6. `identify`;
7. `abstractFun`;
8. `abstractName`.

In addition, `apply` fires once for each disjunction that changes when a
substitution is composed in. Each firing composes `factor` into the store's
substitution and transforms disjunction `id`.

Each rule's effect:

- **`minimize`** drops alternatives. `why` gives the reason for each:
  - `duplicate`;
  - `tautology`: the disjunction holds the empty substitution;
  - `nonNormal`: the alternative takes a term out of normal form (HS
    `substCreatesNonNormalTerms`).

  HS: `EqStore.hs` `simpMinimize`.
- **`removeRenamings`** removes renaming bindings `x ↦ y`. HS:
  `simpRemoveRenamings`.
- **`emptyDisj`** makes the store false. HS: `simpEmptyDisj`.
- **`singleton`**: the lone alternative leaves the store. `factor` is that
  alternative, with new system variables for its local ones (`new`). HS:
  `simpSingleton`; `Substitution.hs` `freshToFree`.
- **`tautology`**: the lone alternative is empty, and the disjunction
  leaves the store.
- **`abstractSortedVar`**: `factor` = `{v ↦ y}`, with `y` new of a smaller
  sort. HS: `simpAbstractSortedVar`.
- **`identify`**: `factor` maps one of two variables with equal images to
  the other. HS: `simpIdentify`.
- **`abstractFun`**: `factor` = `{v ↦ f(x1..xn)}`, with the `xi` new. For an
  AC symbol with differing arity, two variables are used. HS:
  `simpAbstractFun`.
- **`abstractName`**: `factor` = `{v ↦ name}`. HS: `simpAbstractName`.
- **`apply`**: after a composition (the previous `factor`, or `free` of
  `eqs`), each alternative is unified again under the new substitution.
  - If it has no unifier: `dropped` with `why` `noUnifier`.
  - If it has several: a group.
  - HS: `EqStore.hs` `applyEqStore`.

`kept` lists the indices that have members in the result, so `kept` and
`dropped[].k` together cover all indices.

RS: `s/reduction.rs` `cert_simp_events`, `cert_dead_reason`; `eqstore.rs`
(the `simp_*` passes).

**`split`** fields:

- `id`: the disjunction being split.
- `k`: the index of this arm's alternative in the current listing of `id`.
- `armDisj`: a new one-member disjunction. The `singleton` that follows
  names it.
- `subst`: the change to the store's bindings.
- `dead`: as for `eqs`.

A refuted arm with live siblings is a `pruned` entry with `why` = `split`.

---

## 8. Contradiction leaves and witnesses

A leaf, and a pruned entry with `why` = `system`, carry three fields:

- `method`: `contradiction /* <kind> */`, the kind printed by Tamarin's
  `prettyContradiction`.
- `witness`: as listed below.
- `unsupported`: `"contradiction <Kind>"`, present for a kind the checker
  does not have. `<Kind>` is the constructor name of Tamarin's
  `Contradiction` (HS: `S/Contradictions.hs`). For `ForbiddenExp` the field
  is absent only when the node concludes a power `KD(g^c)` whose base `g`
  has no message variable; a bare conclusion `KD(g)`, a message variable in
  the base, or missing evidence keeps the field.

HS: `S/Contradictions.hs` `contradictions`. RS: `s/contradictions.rs`
`first_contradiction`, `witness`; `s/cert/witness.rs` `contradiction_evidence`,
`contradiction_fields`.

| kind (`prettyContradiction`) | `witness` |
|---|---|
| `cyclic` | `{"cycle": [step]}`, a closed path |
| `non-normal terms` | `{"node", "place", "subterm"}`: `subterm` is a redex whose arguments are all in normal form, inside the term at `place` |
| `forbidden KD-fact` | `{"node", "conc", "term"}` |
| `impossible chain` | `{"c", "p"}` |
| `forbidden chain` | `{"c", "p", "start", "ku"}` |
| `non-normal exponentiation rule instance` (ForbiddenExp) | `{"node"}` |
| `non-normal bilinear pairing rule instance` | `{"node"}` |
| `forbidden AC constructor chain` | `{"nodes"}` |
| `incompatible equalities` | `{"disj": id}`, an empty disjunction (−1 for a false store) |
| `from formulas` | `null` |
| `non-injective facts …` | `{"i", "j", "k", "lastIncompatible", "edge": [[i, c], [k, p]], "at": {"prem"|"conc": idx}}` |
| `node … after last node …` | `{"last", "after", "path", "inTrace"}` |
| `contradictory subterm store` | `null` |
| `"t" derived before and after …` (SuperfluousLearn) | `{"term", "node"}` |

The checker has these kinds: `cyclic`, `non-normal terms`, `from formulas`,
`incompatible equalities`, `forbidden KD-fact`, `impossible chain`,
`non-injective facts`, and node-after-last. Every other kind carries
`unsupported`. Any witness field may be `null` when the exporter's re-run
of the detector finds nothing.

---

## 9. Fragment, reasons, forced export

The exporter scans the proof, `prunedOther` and all transitively referenced
sources. It marks records **outside the fragment** if the scan encounters
a construct it cannot classify as supported. Examples include

- an unsupported built-in operator such as `Xor`. The fragment admits
  `Mult`, `NatPlus`, `EMap` and multiset union;
- a constant of a kind other than pub;
- an unsupported rule kind;
- an unsupported contradiction;
- a `last` atom in the initial system (outside the induction hypothesis);
- syntactic atoms, subterm splits outside natural numbers and free constructors or unsupported subterm store inferences;
- a source without a derivation log.

**Outside the store detail.** Once a log holds an out-of-fragment built-in
symbol, the exporter stops writing store detail, from that event to the end
of that log:

- no `eqSimp`, no `eqDisj`, and no dead `reason`;
- `unifiers` = `null`;
- `variantSubsts` and `variantsId` = `null`.

**`reasons`** lists the exporter's diagnostics. Consumers must not use
these strings to decide whether a proof is valid.

**Retained proofs.** If the only issues are contradiction reasons or
`last` atoms, the exporter can retain the full proof tree. It marks the
record with `"fragment": false`, `reasons` and `"forced": true`
(`FragmentIssue::retains_proof` in `s/cert/fragment.rs`). A checker may
reconstruct the proof from this record. It must verify every step,
including closure of every branch, exactly as for an unmarked tree.
The marker grants no exception. A short diagnostic record without a
proof tree supplies no proof.

---

## 10. What a consumer must not assume (summary)

- Variable names and indices, disjunction ids, and step ids are not equal
  across exporters (§2).
- The order of `unifiers` and `variantSubsts`, and of `sources`, `refs`,
  `logs`, `prunedOther` and `pruned`, is unspecified (§2.3, §2.5).
- Case names are not portable; match cases by log (§2.4).
- Members within a group of a listing are unordered (§7).
- Order paths and first-found witnesses are arbitrary valid choices.
- Digests identify bytes, not content; never compare them across exporters.
- Log sharing is a compression with no meaning.

Notes on what an exporter built on the Haskell prover would need are in
[certificate-format-haskell-notes.md](certificate-format-haskell-notes.md).
They are not part of this specification.
