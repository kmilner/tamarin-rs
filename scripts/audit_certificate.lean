
-- Appended on stdin by lean_checker.sh. Inspect the checked environment, even
-- for declarations without #print axioms. Share the work for common dependencies.
open Lean in
run_cmd do
  let env ← getEnv
  let decls := env.constants.foldStage2 (fun acc _ info => acc.push info) #[]
  let hasType (e : Expr) (n : Name) := e.isAppOf n && (env.getModuleIdxFor? n).isSome
  let mut imports : NameSet := {}
  let mut verdicts := 0
  for info in decls do
    -- Count the typed result once, independently of its public alias.
    if info.isTheorem then
      let goal := info.type.getForallBody
      let conclusion := (goal.not?).getD goal
      let isTrace := hasType info.type `Tamarin.Cert.TraceResult
      let isGraph := (info.name matches .str _ "annotated") &&
        [`Tamarin.Cert.NormalForm.HoldsOnAnnotations,
         `Tamarin.Cert.NormalForm.HoldsOnRestrictedAnnotations,
         `Tamarin.Cert.NormalForm.HoldsOnLabelledAnnotations,
         `Tamarin.Cert.NormalForm.WitnessOnAnnotations].any (hasType conclusion)
      if isTrace || isGraph then verdicts := verdicts + 1
    if let .axiomInfo ax := info then
      -- Lean records the tactic's source range on each native_decide axiom.
      -- A hand-written axiom with a similar name must not suffice.
      let some r ← findDeclarationRangesCore? ax.name | throwError "unexpected axiom {ax.name}"
      let map ← getFileMap
      let source := (map.ofPosition r.range.pos).extract map.source (map.ofPosition r.range.endPos)
      unless (ax.name.getPrefix matches .str _ "native_decide") && source == "native_decide" do
        throwError "unexpected axiom {ax.name}"
    -- Every local declaration is visited here, so only imported dependencies
    -- need a transitive lookup. This also catches sorryAx in unused helpers.
    for dep in info.getUsedConstantsAsSet do
      if (env.getModuleIdxFor? dep).isSome then imports := imports.insert dep
  for dep in imports do
    for ax in ← collectAxioms dep do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} via {dep}"
  if verdicts == 0 then throwError "no certificate verdicts found"
  let some result ← IO.getEnv "TAMARIN_AUDIT_RESULT" | throwError "missing audit output path"
  IO.FS.writeFile result (if verdicts == 1 then "1 verdict" else s!"{verdicts} verdicts")
