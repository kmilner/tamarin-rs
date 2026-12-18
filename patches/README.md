# Haskell oracle patch series

`./setup.sh testing` applies [`series`](series) to a copy of the submodule
at `0e88fd511515efc0322c5ee99fa85352540c99a9` to build the Haskell oracle.

- [#1015](https://github.com/tamarin-prover/tamarin-prover/pull/1015)
  ([`83581a3ec`](https://github.com/tamarin-prover/tamarin-prover/commit/83581a3ec2faa4a9ff9bde382fe5d4cc88a53c1a))
  aligns KU reasoning for multiset unions and Diffie–Hellman products with Rust.
- [#1019](https://github.com/tamarin-prover/tamarin-prover/pull/1019)
  ([`b5d2a1500`](https://github.com/tamarin-prover/tamarin-prover/commit/b5d2a15003be1b51a87f2470ef26f2cde7841093))
  preserves whitespace in quoted tactic arguments when parsing and saving proofs.

When tracking pending upstream work, keep one incremental patch per PR in a
separate branch, including stacked PRs, so each patch can be removed on merge.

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
