# Upstream patch series

This branch tracks merged upstream Tamarin changes at
`a75fec7ff13cbfcbb0a67813afb16707e981c06e`. `./setup.sh testing` builds the
oracle from that pin plus the patches that [`series`](series) lists.
Cargo builds the embedded GUI from that pin plus the patches that
[`gui/series`](gui/series) lists. Both are applied to copies; the submodule
stays pristine.

When tracking pending upstream work, keep one incremental patch per PR in a
separate branch, including stacked PRs, so each patch can be removed on merge.

[`pr-994-graph-goal-targets.patch`](pr-994-graph-goal-targets.patch) is the
exception: upstream merged #994 (`2d3f4265`), but a pin that includes it also
includes #960 and other changes not yet ported. The patch carries only the
Haskell side of #994; its header says how it was derived from upstream and
what it adapts to the pin. The frontend side is
[`gui/pr-994-clickable-graph-goals.patch`](gui/pr-994-clickable-graph-goals.patch).
Remove both with the bump past `2d3f4265`.

## GUI patches

[`gui/series`](gui/series) lists upstream changes to `frontend/` and `data/`
that the pin does not have yet. `scripts/gui_sources.sh` applies them, in
order, to the copy of the pinned GUI sources that `scripts/build_gui.sh`
compiles, so every Cargo build embeds the patched GUI. An empty series builds
the pinned GUI; keep the file, because Cargo watches this directory.

The rules are those of the oracle series: one patch per upstream change, in
upstream order. Each patch is the unmodified `frontend/` and `data/` part of
its change and names the upstream commits and the `git diff` command it came
from. A patch whose change the pin already contains is skipped as already
upstream, and `scripts/bump_submodule.sh` reports it for removal.

The oracle does not get these patches. `./setup.sh testing` never builds the
frontend, and the gates compare server responses, not the browser's files. GUI
patches are therefore not part of the oracle fingerprint: changing one neither
rebuilds the oracle nor invalidates caches, captures or `ci_ref_fast.tsv`.
A change that also alters server output needs its Haskell part in `series`
and a port, as #994 did.

The current series carries #994's frontend and the frontend changes it builds
on (#990, `884d1f69`, #995). Remove them with the bump past `2d3f4265`.

## Validation

Build both provers, then run the headline parity gates and upstream command
regressions:

```bash
./setup.sh testing
cargo build --release -p tamarin-prover
scripts/test.sh proof
scripts/test.sh web
scripts/test.sh regressions
```

The proof and web gates fill or reuse oracle caches under `scripts/.gate_cache`.
The pin and patch contents identify the oracle generation; older caches stay
available to other checkouts. Rust binary changes do not invalidate Haskell
results. Read each run's final verdict to establish parity.

Rust excludes observational equivalence (`--diff`) and the unported
ProVerif/DeepSec exporters. Supported scenarios are selected individually from
upstream command sidecars, including negative cases and export round trips.
See [TESTING.md](../TESTING.md) and [scripts/README.md](../scripts/README.md).

## Updating upstream

Update the submodule and port newly merged changes together. Pending behavior
belongs on a separate branch; remove merged patches and refresh remaining
patches when rebasing that branch onto the updated pin.

Rebuild the oracle and recertify reference captures and both corpus gates after
changing the pin or patch contents. Do not edit producer inputs during a gate
run, and do not delete older cache generations.
