# Haskell oracle patch series

`../setup.sh testing` applies the files listed in `series`, in order, to a
worktree of the pinned `tamarin-prover` submodule. The submodule itself stays
pristine.

| Patch | Upstream | Notes |
|---|---|---|
| `tamarin-prover-pr-882.patch` | [PR #882](https://github.com/tamarin-prover/tamarin-prover/pull/882) | Stored-formula normalisation, including the upstream always-normalise safeguards. |
| `tamarin-prover-pr-910.patch` | [PR #910](https://github.com/tamarin-prover/tamarin-prover/pull/910) | Parser and pretty-printer fixes for issues #904–#909. |
| `tamarin-prover-pr-919.patch` | [PR #919](https://github.com/tamarin-prover/tamarin-prover/pull/919) | Preserve exponentiation grouping under user-defined AC operators. |
| `tamarin-prover-pr-920.patch` | [PR #920](https://github.com/tamarin-prover/tamarin-prover/pull/920) | Make `--parse-only` output round-trip. |
| `tamarin-prover-pr-924.patch` | [PR #924](https://github.com/tamarin-prover/tamarin-prover/pull/924) | Reject unknown tactic presorts with an actionable parser error. |
| `tamarin-prover-pr-925.patch` | [PR #925](https://github.com/tamarin-prover/tamarin-prover/pull/925) | Track outer variables correctly below nested guarded binders during natural-number sort checks. |
| `tamarin-prover-pr-928.patch` | [PR #928](https://github.com/tamarin-prover/tamarin-prover/pull/928) | Fix invalid web HTML, modernize help markup, and move lemma instruction styles into CSS. Captured at `c23bad64f0823793a7ec897850e3b315713cc5ba`. |
| `tamarin-prover-pr-992.patch` | [PR #992](https://github.com/tamarin-prover/tamarin-prover/pull/992) | Warn about user equations at an AC operator that are not AC-coherent ("AC Coherence Warning"), apply `[convergent]` per `equations` block, and never treat an equation with an AC symbol in its left-hand side as subterm convergent. Captured at `062eea3f5f43474abe5de293a39e4e93b4ee06d7` and rebased onto this pin: `Wellformedness.hs` also imports `runReader`, which the PR's base already had, and the conflicting `Git revision`, `Compiled at` and `processing time` lines of twelve `case-studies-regression` files take the PR's text. |

When a PR lands, bump the submodule, remove its line from `series`, and delete
its patch. `scripts/bump_submodule.sh --check` identifies patches that are
already present upstream or no longer apply cleanly.
