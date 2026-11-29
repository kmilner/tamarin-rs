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
The default build uses Maude. The experimental proved-only and native backends can run supported theories
without a Maude executable. See the [backend coverage table](https://github.com/kmilner/tamarin-algebra/blob/main/lean/README.md#coverage-and-remaining-work)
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

`--algebra-backend=maude` (the default) answers unification, matching,
normalization and variant queries with a Maude subprocess.
`--algebra-backend=proved-only`, in a build with
`--features lean-unification`, answers them in-process from a Lean library
whose exports are proved correct, and starts no Maude. It works in batch mode,
in `interactive` mode and in `variants` mode:

```bash
cargo build --release --features lean-unification
tamarin-rs --algebra-backend=proved-only --prove theory.spthy
tamarin-rs interactive --algebra-backend=proved-only /path/to/theories
```

`--algebra-backend=native`, in the same build, also starts no Maude. Every
query that the Maude backend hands to Maude is answered by proved code, and
every other query is answered exactly as on the Maude backend, by its Rust
front ends. Its AC and C unifications run a proved port of Maude's own
unification algorithm under Maude's term order on the theory's module, so
they list Maude's unifiers in Maude's order. Its variant queries go first to
a proved export of the same library that lists Maude's `get variants`
reply, Maude's variants in Maude's order and numbering. Its family is a
complete set of variants whenever the equations are convergent, as Maude
assumes and as the certifier below establishes for the tables it accepts;
that is proved, so the family is used without a further check. The export
gives up on a theory whose AC equations are not AC-coherent, on a query
with a kind-level product, and when its fuel runs out. Native then asks the
unproved generator of Maude's listings behind that export, and uses its
family only once the proved certificate checker has accepted it; where that
generator gives up too or the checker refuses its family, native's own
variant solvers answer. Native therefore prints what the Maude backend prints
on every theory of the regression corpus but one, whose equation is not
AC-coherent: there Maude's listing misses a variant and the checker refuses
it. All three
backends print the AC coherence warning described below for that theory. It is faster
than proved-only on theories with many unification queries.

Proved-only sends its variant queries to the same proved export first, in
the same form, so it too lists Maude's variants in Maude's order and
numbering. On a rewrite table the certifier described below accepted, it
uses the family as native does; on any other table it uses it only once the
proved certificate checker has accepted it, as it does every family there,
so that equations that are not convergent still stop the run. Where the
export gives up, does not take the query because the theory's rewrite table
has a name constant, or the checker refuses its family, proved-only does not
ask the unproved generator: its own variant solvers answer, and each of their
families is used only once the checker has accepted it.

Proved-only answers a unification with the family of its proved total
unifier, which lists its unifiers in its own order and numbers their
witnesses its own way. It also lists the family native lists, with the
Maude backend's factoring and composition around the proved port of Maude's
algorithm, and where that family is not the total unifier's it asks a
further proved export, `tamarin_theory_unify_check`, whether it is a
complete set of unifiers of the request. It answers with native's family
only when the export accepts it, and with the total unifier's otherwise.
The export reads each member literally, as a substitution of the request's
variables; the rows Rust sends give every request variable its own row (one
a member leaves unbound as itself) and every other variable an identifier
above the request's, and the family used is the one those rows read back
to, so the export and the prover read the family alike. Proved-only
therefore prints what the Maude backend prints on 450 of the 451
theories of the regression corpus; the other is the theory above whose
equation is not AC-coherent, where it prints what native prints.
`TAM_RS_NATIVE_REFERENCE=unify` turns the proposal off.

Tamarin requires a theory's equations to be convergent and has always taken
the author's word for it. The native backend checks instead: a proved
certifier examines the theory's rewrite table. It accepts the tables of the
built-in theories; a table with user equations it may or may not accept.
Results over an accepted table rest on no assumption about the equations.
When it does not accept the table, the run goes ahead on the author's word,
as every Maude run does, and says so once per theory on stderr:

```
[Theory T] note: the equational theory's convergence was not certified by the proved checker; results assume the user-specified equations are convergent, as Maude-based Tamarin also assumes
```

The line never appears on the Maude backend, which has no certifier, and
`--quiet` drops it. Standard output is the same with and without it.

On such a table, a variant query that no specialised solver answers goes to
a folding search that relies on the author's word that the equations also
have the finite variant property. Without that property no complete set of
variants exists and the search would never end. Native and proved-only
therefore stop it after 65536 narrowing sites (12 s on `f(s(x)) = s(f(x))`;
`TAM_RS_NATIVE_VARIANTS_WORK` sets the bound, `0` removes it). The run then
fails with an error that names the term and says that variant computation
did not finish. Before the error it prints on stderr the theory's Subterm
Convergence and AC Coherence warnings, in the words of the wellformedness
report, which such a run does not reach. No incomplete set of variants is
used, Maude is not asked, and nothing is written to standard output. On
native and proved-only the proved export of Maude's listings runs first and
gives up after 1024 narrowing layers (`TAM_RS_MAUDE_VARIANTS_FUEL`), 17 s on
`f(s(x)) = s(f(x))`. Its reply says that its search ran out, so the
generator behind it, which would run the same search to the same end, is not
asked, and both backends fail there after 29 s. The heaviest variant queries
of the regression corpus need at most 48 layers. On the Maude
backend, Maude's variant computation does not return on such a theory.

The wellformedness report's "AC Coherence Warning" (upstream PR 992, carried
in [`patches/`](patches/README.md)) names each equation that rewrites at an
AC operator but does not apply when that operator has further arguments. Like
Tamarin, the check asks the algebra backend: for each equation with an AC
operator at the root of its left-hand side, it matches the extended left-hand
side against every rule and normalizes the results. On native and proved-only
the Lean matcher and normalizer answer those questions; on an uncertified
table the normalizer's answer is the normal form only under the premise that
the equations are convergent. The rest of the check (the extension, the
shortcut through a variable that absorbs the extra arguments, the comparison
of normal forms) is unproved Rust on all three backends, as is the rest of
the wellformedness report. It decides a warning, not a verdict.
Parallel proof search (`--processors`) runs on both backends and prints the
same proofs for every worker count; a proved-only run shares one in-process
session among its workers instead of a pool of Maude processes (see
[parallel proof search](docs/PERFORMANCE.md#parallel-proof-search)).
[TESTING.md](TESTING.md#algebra-backends) describes the tests and the
regression gate that compares the two backends.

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
