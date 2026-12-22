# Compatibility and porting status

[Back to README](../README.md)

Commands below run from the repository root.

## Parity status

The correctness criterion is byte-identical raw `--prove` output, ignoring
the volatile header lines (Git revision, compile time, processing time, and
the `analyzed:` path).
The proof gate (`scripts/test.sh proof`) compares stdout and exit status for
the 523 theories in `scripts/parity_corpus.txt`. The explicit list covers
classic and AKE protocols, XOR / bilinear-pairing / multiset theories,
auto-sources, accountability, SAPiC and upstream regressions. Each runs
with `--prove` and any per-theory options in `scripts/file_flags.tsv`.
Equivalence mode, negative inputs, export-only scenarios and extra command
sidecar options require separate coverage; see
[regression coverage](../TESTING.md#upstream-regression-coverage).

Stored proofs are validated, not just displayed: loading a proof-carrying
file replays every stored step against a freshly derived constraint system,
with cross-prover replay checked by focused regressions.

The interactive web UI (`interactive` subcommand) is verified by a crawl
gate (`scripts/test.sh web`) over 78 theories: both servers load the same theory
with the same flags, autoprove each lemma, and compare proof-tree, constraint-system,
graph and source pages. HTML is compared byte for byte, including highlighting,
markup and whitespace, except for environment fields such as timestamps and
work-directory paths. JSON envelopes also allow different key order and
encoding. Proof-node visits are capped at 400 per theory by default; truncated
crawls are reported, and `FAIL_ON_CAPPED=1` makes them fail the gate. Within
that coverage, `scripts/websweep_ledger.tsv` records accepted differences;
unexplained differences and missing comparisons fail the gate. The ledger is
not a claim that a fresh run passes.

Each gate saves its log, results and exit status under `scripts/results/`.
Use the final verdict to assess parity; neither warm caches nor focused
regression passes certify a full corpus. See [TESTING.md](../TESTING.md) for
the verification policy.

## Proof reverification

Use `./setup.sh testing` to build the pristine pinned Haskell prover used for
internal testing. The pinned build replays the Rust proofs for all eight benchmark
theories. Tamarin 1.12.0 cannot replay four of them. Please report output
differences even if the proofs cross-verify. See the [replay results](PERFORMANCE.md).

## Implemented

- **Parser:** full `.spthy` grammar — `macros:`, `predicates:`, `equations:`,
  `restrictions:`, `tactic:`, `heuristic:`, `#define`/`#include`
  preprocessing, multi-line comments, Unicode symbols — plus the
  wellformedness checks (`tamarin_theory::wellformedness`).
- **Elaborator:** rule signatures, lemma formulas → guarded form, macro and
  predicate expansion, restriction insertion, source-kind classification.
- **Builtins:** `hashing`, `symmetric-encryption`, `asymmetric-encryption`,
  `signing`, `revealing-signing`, the four `dest-*` destructor builtins,
  `diffie-hellman`, `xor`, `bilinear-pairing`, `multiset`,
  `natural-numbers`, `locations-report`, `reliable-channel`, plus custom
  functions and equations.
- **Solver:** full constraint-system port — simplification, source
  refinement/saturation, chain extension, contradiction detection,
  induction, stored-proof replay with plain-load proof validation, and
  AC-modulo unification via pooled Maude.
- **`--auto-sources`:** automatic sources-lemma generation
  (HS `addAutoSourcesLemma`) in batch and interactive mode, also enabled by
  an in-file `configuration: "--auto-sources"` block.
- **SAPiC `process:`** — the process-calculus frontend follows HS
  `Sapic.translate` for core constructs, mutable state, locks, `let`
  bindings/destructors, secret/private channels, progress and
  reliable-channel translations, `report()`, and the pure-state path the
  in-file `options: translation-state-optimisation` opts into.
- **Accountability** — `test` case tests and `accounts for` lemmas expand
  into the verification-condition lemmas (six per case test plus one
  `_verif_empty` per lemma) and case-test predicates, with the
  "Accountability (RP check)" wellformedness report
  (HS `Accountability.translate` / `Accountability.Generation`).
- **Heuristics:** smart (`s`/`S`), goal-number (`C`/`c`), injective
  (`i`/`I`), SAPiC (`p`/`P`), oracle (`o`/`O`), and `tactic:` rankings —
  per-file, per-lemma, or CLI-overridden (HS `selectHeuristic`).
- **CLI:** `--prove`/`--lemma`, `--heuristic`, `--oraclename`,
  `--oracle-only`, `--processors`, `--maude-processes`,
  `--derivcheck-timeout`, `--stop-on-trace` (all five policies —
  `dfs`/`bfs`/`seqdfs`/`sorry`/`none` — including in-file
  `configuration:` blocks), `-D` defines, `--parse-only`,
  `--precompute-only`, `-o/--output` and `-O/--Output`,
  `--quit-on-warning`, `--saturation`, `--open-chains`, `--no-ndc`,
  `--partial-evaluation=summary|verbose` (abstract-interpretation
  fixpoint, refined-rule re-emission, stderr step trace),
  `--output-json`/`--output-dot` for solved traces and
  `--graph-simplification=0|1|2|3` (default 2). Level 0 shows the full
  graph and level 3 collapses internal adversary steps. The interactive
  graph links clickable goals to their proof methods. Other options include
  `-m/--output-module` for
  `spthy`/`spthytyped`/`msr` (checked theory export), the `--with-maude`
  path, and the `--with-dot`/`--with-json` renderers interactive mode
  draws graphs with; exit codes and summary lines mirror HS.
  `--quiet`, `-v/--verbose` and `--no-compress` are accepted
  without changing batch output: `--quiet` and `--no-compress` are inert
  in HS too, and HS's verbose stderr trace has no port yet.  `--bound=N`
  truncates batch `--prove` search at proof depth N with
  `sorry /* bound N hit */` leaves (HS `boundProofDepth`); in interactive
  mode it is accepted but dead, as in HS (the web routes carry their own
  per-request bound).
  Command-line help and diagnostics may differ from tamarin-prover; flag
  names and value semantics should match.
- **Subcommands:** `interactive` (HTTP server), `variants` (DH/BP
  intruder-rule variants dump), `test` (install self-check).

`--parse-only` prints the open theory without starting Maude. It checks the
syntax of explicit intruder rules and omits them from the printout. Loading
for export or proving also resolves the functions named by those rules when
building the deduction cache. All three supported output modules require a
working Maude executable.

### Conditional directives

Conditional directives (`#ifdef`, `#else`, `#endif`) must occupy their own
physical lines, with optional indentation and same-line trailing comments.
The condition must stay on the `#ifdef` line. Active code parses comments and
quoted text normally. In inactive branches, every conditional line is structural;
all other text is ignored, including incomplete declarations, quotes, and brackets.

## Known differences

- **Tactic regular expressions.** Rust uses `fancy-regex` for tactic selectors.
  Some PCRE constructs accepted by Haskell, including branch-reset groups
  (`(?|...)`), produce a ranking error when the selector is evaluated.
- **Variable indices.** Rust uses `u64` for explicit suffixes such as `x.1`
  and for generated variables. Haskell uses unbounded integers. Keep indices
  well below `u64::MAX` because fresh names and substitution shifts can
  cause the prover to panic with `variable index space exhausted`.
- **Unicode character classes.** Identifiers, whitespace, fact-name
  capitalisation and case-insensitive comparisons use Rust's `char`
  methods (`is_alphanumeric`, `is_whitespace`, `is_uppercase`,
  `to_lowercase`, ...), where Haskell uses GHC's `Data.Char`. The two
  disagree on some non-ASCII characters: Rust follows a newer Unicode
  version, counts combining marks and some symbols as alphabetic (U+1885,
  U+24D0), treats U+0085 and U+2028/2029 as whitespace, and uses full rather
  than single-character case mappings (`İ` lowercases to `i` plus U+0307).
  ASCII input is unaffected.
- **Multiset union chains.** Haskell's `openGoals` (`Goals.hs`) treats a
  chain goal whose `KD` conclusion is a multiset union as solved when every
  component is a message variable with an earlier `KU` action
  (`allMsgVarsKnownEarlier`). Knowing the components does not give a
  deduction path to the required `KD` premise, so Haskell can report false
  attacks and false exists-trace results. In
  `tests/fixtures/union_hidden_name.spthy`, Haskell 1.12 verifies that a
  never-sent name leaks and falsifies its secrecy. The port keeps such chains
  open and lets the chain solver try the direct edge and each projection. It
  reports the name as secret in ordinary proof search.
  `cli_port.rs` (`union_chain_stays_open`) pins the verdicts. Resolving
  these chains during precomputation can change source cases and their
  names. With `--auto-sources`, Rust can omit an `AUTO_typing` lemma that
  Haskell generates. Searches that Haskell ends with a spurious trace can
  take longer in Rust or run indefinitely.
- **Constructor KU annotations.** On a normal dependency graph, KU of a
  pair or inverse requires earlier KU of its arguments. For multiset
  union and Diffie–Hellman products, each nonempty proper group of
  operands is also an argument under associativity and commutativity.
  Multiplicities matter. The pinned Haskell version visits only the
  individual flattened operands, so substitution or lemma reuse can
  change the verdict
  ([#59](https://github.com/kmilner/tamarin-rs/issues/59)).
  Rust adds larger groups on demand for KU guards, existing actions and
  KD ordering. An unconstrained guard can still match exponentially many
  groups. These are annotations on normal graphs, separate from protocol
  trace events. A restriction forbidding `KU(a ++ b)` can therefore
  exclude a trace with `K(a ++ b ++ c)`. TamarinDyLean's trace coverage
  theorem assumes KU-free restrictions. The input restriction on products
  outside exponents still applies.

## Not yet ported

- **Observational equivalence.** The parser library can read diff theories.
  The CLI and proof engine do not support proving them with `--diff`.
- Export modules: `-m proverif`/`proverifequiv`/`deepsec` and their
  satellite flags (`--replication-bound`, the `--proverif-no-*`
  family) — the HS `Export.hs` backend. The three values parse; a run
  that reaches them fails with a "not yet ported" message. The reference
  output for these backends is outside the proof and web parity gates.

Diff theories are recorded with their canonical `--diff` invocation in
`scripts/file_flags.tsv`; they join `scripts/parity_corpus.txt` once the
feature lands.
