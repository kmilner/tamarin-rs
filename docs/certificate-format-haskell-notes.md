# Producing certificate format 8 from the Haskell prover

These notes list what an exporter built on `tamarin-prover` would need to
write the [certificate format](certificate-format.md). They are not part of
the specification. Some events need solver-internal information that
Haskell does not readily expose. Paths use the abbreviations of the
specification's conventions; no design is proposed.

## A first interoperability test

Use [Never.spthy](../crates/tamarin-prover/tests/fixtures/certify/Never.spthy)
to exercise both trace quantifiers and both search outcomes with two rules.
From the repository root, generate a Lean module and inspect its embedded records.

```bash
model=crates/tamarin-prover/tests/fixtures/certify/Never.spthy
tamarin-prover --prove "$model"
tamarin-rs --cert Never.lean "$model"
```

| Lemma | Search result | Rust proof record | Lean declaration suffix |
|---|---|---|---|
| `unique` | Complete proof | `Never.Certified.unique.exportJson` | `.certified` |
| `never_start` | Trace found | None | `.attack` |
| `some_go` | Trace found | None | `.certified` |
| `twice` | Complete proof | `Never.Certified.twice.exportJson` | `.noTrace` |

Both proofs refer to the same rule table in `Never.Certified.theoryExport` and use
no source records. Start with these proofs. Check that their rule digests
resolve and that each proof closes all its branches. Compare the statements
and results across provers. Variable names, table indices and the order of
independent steps can differ.

For the two trace results, the standalone exporter uses the solved systems
to build execution witnesses. A missing proof record alone says nothing
about the verdict. An unfinished search supplies neither kind of evidence.
See [the generated Lean declarations](certificate-lean-module.md#7-the-public-declarations)
for the statements to check.

## Recording solver events

Two facts shape every entry:

- `Reduction` is `StateT System (FreshT (DisjT …))`. A branch dropped by
  `contradictoryIf` or by an empty `disjunctionOfList` leaves no trace, and
  `System` carries no log.
- A log added to `System` must stay out of its `Eq`, `Ord`, `Binary` and
  `NFData` instances. Two places compare systems: `execProofMethod`'s
  `sys' /= cleanup sys` check, and `removeRedundantCases`.

| event / field | what is needed | where Haskell computes it | why it is hard |
|---|---|---|---|
| `eqSimp` (every firing: `rule`, `id`, `factor`, `dropped`, `from`, `kept`, `new`) | a trace of each simplification firing, with the origin of every alternative | `EqStore.hs` `simp`, `simp1`, `foreachDisj`, `simpMinimize`, `simpRemoveRenamings`, `simpEmptyDisj`, `simpSingleton`, `simpAbstract*`, `simpIdentify`, `applyEqStore` | `simp` is `whileTrue simp1` in `StateT EqStore`; each rule returns only `Bool`. Disjunctions are `Set`s, so every `S.map` and `S.fromList` re-sorts and merges alternatives, and positions (`from`) are lost. Duplicates vanish silently inside the `Set`. `simpMinimize` filters with `isContr` and does not say which alternative failed or why. `applyEqStore` re-unifies each alternative inside `concatMap` and loses the unifier-to-alternative map. `new` comes from `freshLVar` in `MonadFresh`. |
| `eqs.unifiers` order, `k`, `armDisj` | the listing of the unifiers, and the index of each fork branch in it | `EqStore.hs` `addEqs` (`unifyLNTermFactored`, Maude's order, then `S.fromList`); `S/Reduction.hs` `solveTermEqs`; `EqStore.hs` `performSplit` (`orderedSubsts`) | The branches are enumerated in `orderedSubsts` order (sorted after `dropNameHints`) through `disjunctionOfList`, which carries no index. The store's set order is never exposed. The index must be recomputed, and that order depends on `freshLVar` numbering. |
| `eqs.free` | the syntactic part of the unification | `Unification.hs` `unifyLNTermFactored` (first component) | Available, but consumed directly by `applyEqStore`. It must be threaded out. |
| `eqs.chosen`, `matcher` | the store's bindings after the step; a matcher from the unifier to them | — | `chosen` can be read off the final store. `matcher`: no Haskell counterpart; it is the exporter's own AC matching, which Haskell never needs. |
| `eqs.permuted`, `permutes`, `swap` | which unifiers were dropped, the kept unifier each was matched against, and by which test | `EqStore.hs` `removePermutations` (`removePerm`, `isPerm`, and the local `equalUpToRenaming`) | Returns only the new store. The test is a disjunction of three Bools, and `equalUpToRenaming` discards the renaming it finds. |
| dead `eqs` / `split` (`reason`, `disj`) | why the store became false | `S/Reduction.hs` `noContradictoryEqStore`; `S/Goals.hs` `solveSplit` (`contradictoryIf (eqsIsFalse …)`) | The branch disappears from `DisjT`. The reason exists only inside the `simp` trace (row 1). |
| `split.k` | the index of the arm in the store's listing | `S/Goals.hs` `solveSplit` → `performSplit`, `disjunctionOfList` | Same as `eqs.k`: the arms are enumerated in `orderedSubsts` order, without an index. |
| `subst` placement, `nodeMerge` | the points where the store's substitution is applied; which node ids merged | `S/Reduction.hs` `substSystem`, `substNodes`, `substNodeIds` (`whileChanging`), `setNodes` (`groupSortOn fst`) | Application points are spread over every solver function that calls `substSystem`. The merge groups and the `SplitLater` rule equations stay internal to `setNodes`. |
| `rename` (`map`, `eliminated`) | the renaming made at the end of a step | `LTerm.hs` `renamePrecise`; `S/ProofMethod.hs` `cleanup` | `renamePrecise` runs `evalState` over a private map and returns only the renamed system. `cleanup` then empties `sSubst`, so the eliminated domain is not reported either. |
| `source.inst`, `source.new`, `app`'s `rename` | the instantiation of the refined case and the renaming away from the goal | `S/Sources.hs` `applySource` (`evalBindT (someInst …) keepVarBindings`), `matchToGoal` (`rename` under `evalFresh`) | The bindings live in `BindT` and `FreshT` and are discarded by `evalBindT` and `evalFresh`. |
| source records: per-case derivation `logs`, `precompute` `pruned`, `restrict` | the log of every case through every saturation pass, and every branch dropped on the way | `S/Sources.hs` `precomputeSources`, `initialSource`, `saturateSources`, `refineSource`, `solveAllSafeGoals` | A `Source` holds only its goal and `Disj [([String], System)]`. Passes run with `parList rdeepseq`. Dropped branches (`contradictoryIf (contradictorySystem …)`, a false store) vanish from `DisjT`. `restrict stableVars` silently drops bindings of `sSubst`. Sources are computed once and stored in `pcSources`, so logs would have to live in the `Source` (and its `Binary` instance) and survive `cleanupCaseNames`. |
| `pruned` `redundant` (`keep`, `renaming`, `compared`) | which case was kept for each dropped one, and the renaming between them | `S/Sources.hs` `removeRedundantCases` (`sortednubBy compareSystemsUpToNewVars`, `renameDropNameHints`) | Returns only the survivors. The normalising renaming is computed per system inside `evalFresh` and `evalBindT`, then discarded. |
| `prunedOther`, `apply` entries | the cases of an applied source that did not fit the goal, with their refinement events | `S/Sources.hs` `matchToGoal` → `refineSource` | Cases that fail refinement are dropped from the `Disj` without a trace. |
| `refinedIdx` | the position of the case among the surviving refined cases | `S/Sources.hs` `refineSource`, `applySource` (`disjunctionOfList $ getDisj …`) | `disjunctionOfList` carries no index. |
| contradiction witnesses | the object each detector found | `S/Contradictions.hs` `contradictions` and its tests | Each test is a `guard` over a `Bool`, so the found object is computed and discarded. `D.cyclic` returns `Bool` (no cycle); `hasNonNormalTerms` uses `any`, discarding the node, the place and the redex; `hasImpossibleChain`, `hasForbiddenChain`, `hasForbiddenKD` and `hasForbiddenExp` use `any`, discarding the chain or node. `nonInjectiveFactInstances` returns `(i, j, k)` but drops the edge and the place of `j`'s fact from `injectiveInterferenceCandidates`. `nodesAfterLast` gives no path. `IncompatibleEqs` does not name the disjunction. (`from formulas` has no witness: the log records the formula that made the store false.) |
| `evalAtoms.byLast` | which clause decided each atom | `S/Simplify.hs` `partialAtomValuation`, `evalFormulaAtoms` | `partialAtomValuation` returns `Maybe Bool` per atom, so the deciding clause is lost. `f` and `f2` themselves are available in `reduceFormulas`. |
| `allInst.guards`, `inst`, `instance` | the match of each guard against the system's actions, the bound images, and the instance before normalisation | `Sys.hs` `impliedFormulas`; `S/Simplify.hs` `insertImpliedFormulas` | `impliedFormulas` returns only the normalised implied formulas. The matching substitution and the matched actions are internal. |
| `merge`, `mergeEdges` | which nodes merged and why; which edge pairs forced each equation; the first clash | `S/Simplify.hs` `enforceNodeUniqueness` (local `merge`), `enforceEdgeUniqueness` | Each returns only `ChangeIndicator` after posing node equations, and a clash is a bare `contradictoryIf`. |
| `lastInjMerge` | the candidates `(i, j, k, edge, at)` and the ordering that refutes | `S/Simplify.hs` `mergeLastInjectiveFactNodes`; `S/Contradictions.hs` `injectiveInterferenceCandidates` | Candidates are filtered and then turned into equations. The edge and place are not kept. |
| `fatom` / `fall` ground (`injective facts`) | the case, the behaviour, the nodes, the premises, and the argument or width | `S/Simplify.hs` `simpInjectiveFactEqMon`; `InjFacts.hs` `trimmedPairTerms` | The rule inserts the implied formulas directly, so the matched pair and the behaviour are local. |
| `formulaNorm` | each stored formula before and after substitution and normalisation | `S/Reduction.hs` `substSystem` (`substPart sFormulas`, …) | `substPart` maps `apply` over the stored set, which re-normalises and deduplicates. The pairing of old and new is lost. |
| `fconj`, `fdisj`, `fatom`, `fall`, `fneg*`, `fex` | the decomposition steps of a formula insertion, including new variables | `S/Reduction.hs` `insertFormula` (local `insert'`) | The steps are recursive calls with no record. `fex` draws its variables with `freshLVar` in `FreshT`. |
| dropped candidates `forbiddenEdge`, `illegalCoerce`, `openChain`, `deadChain`, `noRule`, `clash` | the chain goal, filter or immediate failure, optional candidate and witness, and the shape mismatch | `S/Goals.hs` `solveChain` (local `forbiddenEdge`, `illegalCoerce`, `contradictoryIf (isMsgVar m)`), `solvePremise`, `solveAction`; `S/Reduction.hs` `solveFactEqs`, `solveRuleEqs`, `solveListEqs` | All are `contradictoryIf` on a `Bool`, or an empty `disjunctionOfList`, so the dropped branch vanishes. `forbiddenEdge` does not report which clause held. |
| `node` (`inst`, `new`, `rule` index, `variantSubsts`, `variantsId`) | the rule chosen, its fresh instance, and its variants as a listed disjunction | `S/Reduction.hs` `labelNodeId` (`importRule` = `someRuleACInst` under `evalBindT`), `solveRuleConstraints`; `EqStore.hs` `addRuleVariants` | The choice is `disjunctionOfList rules`, which carries no index, so the rule must be found again by equality. The renaming is discarded by `evalBindT`. The variants' `Set` order has the same problem as `unifiers`. |
| `new` lists in general, and `exploit*`, `requiresKU`, `kdPremise`, `chainUnion`, `fnegLast` | the variables each step draws | `LTerm.hs` `freshLVar` via `MonadFresh` (called from `labelNodeId`/`exploitPrem`, `insertAction`, `solvePremise`, `solveChain`, `insertFormula`) | No event is attached to a draw. The only alternative is to diff free variables around every sub-step, and the sub-steps interleave. |
| `less` (`why`, written only on change) | each insertion that changes the less store | `S/Reduction.hs` `insertLess` (`S.insert`, whose `Eq` ignores the reason); `S/Simplify.hs` `freshOrdering`, `exploitUniqueMsgOrder`, `addNonInjectiveFactInstances` | `insertLess` cannot tell whether the set changed. Because `Eq LessAtom` ignores the reason, a reason update is invisible. |
| `staleGoal.merge` | the last merge of a node whose rule equations went to a split | `S/Reduction.hs` `setNodes` (`solveRuleEqs SplitLater`) | The merge and its disjunction id are not linked anywhere. |
| `induction.ih` | the induction hypothesis on its own | `Guarded.hs` `ginduct`, `toInductionHypothesis` | `ginduct` returns only the base and step formulas; `ih` must be recomputed. |
| `step.id`, case `log` boundaries | the point where each step begins and ends | `S/ProofMethod.hs` `execProofMethod` (`process`) | `runReduction` returns only the final systems (after `cleanup`, `removeRedundantCases` and `distinguish`); the step's internal events are not available. |
| `disjImport` | the map from a case's disjunction ids to new ids | `S/Reduction.hs` `conjoinSystem` (`mapAccumL addDisj`) | The new ids are available (`splitIds`), but the case-side ids are dropped when `getConj` is mapped to `snd`. |
