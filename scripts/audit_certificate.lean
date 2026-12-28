import Lean

/-!
# Audit compiled certificate declarations

    lean --run audit_certificate.lean OUT_DIR FILE.lean

The gate writes a compiled module and a manifest to `OUT_DIR`. This process
imports the module and inspects its declarations without elaborating the
certificate again. `FILE.lean` supplies the name shown in diagnostics and
the report.

The audit checks axiom dependencies for every declaration, including proof
helpers. It also checks verdicts in both directions. A verdict name must
identify a theorem about the corresponding theory and lemma, and a recognized
verdict type must appear under a verdict name. The manifest lets us check
that the theory reader introduced the referenced constants.

Only after all checks pass and at least one verdict is present do we print
the verdicts in source order.
-/

open Lean

namespace CertificateAudit

/-- Allowed imported axioms. `nativeAxiom` checks local axioms separately. -/
def axioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Map the verdict in a theorem name such as `«T».«L».certified.result`
to the constructor required in its `TraceResult` type. -/
def traceVerdicts : List (String × Name) := [
  ("certified", `Tamarin.Cert.TraceVerdict.certified),
  ("attack", `Tamarin.Cert.TraceVerdict.attack),
  ("noTrace", `Tamarin.Cert.TraceVerdict.noTrace)]

def traceResult : Name := `Tamarin.Cert.TraceResult
def universalNegation : Name := `Tamarin.Cert.universalNegation
def theoryType : Name := `Tamarin.Semantics.Theory
def lemmaType : Name := `Tamarin.Semantics.Lemma

/-- Signature flags required by each deduction normal form. Keep these
conditions in sync with `Tamarin.Cert.Builder.ndOf`. -/
def normalForms : List (Name × List (Name × Bool)) := [
  (`Tamarin.Cert.NDSpec.std, [(`Tamarin.Semantics.Signature.dh, false)]),
  (`Tamarin.Cert.NDSpec.dh, [(`Tamarin.Semantics.Signature.dh, true)])]

def signature : Name := `Tamarin.Semantics.Theory.sig

/-- A graph over arbitrary rule variants need not describe the input theory.
Accept `T.rules` directly or `(g T …).getD []` with a library function from
this list and numeric arguments after `T`. -/
def variantFunctions : List Name := [
  `Tamarin.Cert.Algebra.computeVariants,
  `Tamarin.Cert.Algebra.numericVariants]

def rulesOf : Name := `Tamarin.Semantics.Theory.rules
def freshValues : Name := `Tamarin.Semantics.FV
def publicValues : Name := `Tamarin.Semantics.PV
def pubConst : Name := `Tamarin.Semantics.PubConst
def constInj : Name := `Tamarin.Cert.ConstInj
def bookRestrictions : Name := `Tamarin.Semantics.Theory.bookRestrictions
def evidence : Name := `Tamarin.Cert.Algebra.Evidence
def holds : Name := `Tamarin.Semantics.Holds

/-- Describe an allowed type for `«T».Certified.«L».annotated`.
The basic form is `S FN PN T V ND L`, where `S` is the predicate in `head`. -/
structure Statement where
  head : Name
  /-- Negate the whole predicate (`¬ S …`). Require trace coverage so that
  a missing graph cannot account for the failure of the predicate. -/
  negated : Bool := false
  /-- Use `S FN PN T V W ND L` with labelled variants `W` and a lemma from
  `GeneratedSources`. The lemma refers to labels added by `--auto-sources`. -/
  labelled : Bool := false
  /-- Allow `universalNegation L` in place of `L` inside the predicate. -/
  negation : Bool := false

def statements : List Statement := [
  { head := `Tamarin.Cert.NormalForm.HoldsOnAnnotations, negation := true },
  { head := `Tamarin.Cert.NormalForm.HoldsOnRestrictedAnnotations, negation := true },
  { head := `Tamarin.Cert.NormalForm.HoldsOnRestrictedAnnotations, negated := true },
  { head := `Tamarin.Cert.NormalForm.WitnessOnAnnotations },
  { head := `Tamarin.Cert.NormalForm.HoldsOnLabelledAnnotations, labelled := true }]

/-- Allowed choices of fresh and public value types for graph verdicts. -/
inductive Values where
  /-- Use natural numbers (`FV`) and byte strings (`PV`). -/
  | concrete
  /-- Quantify over `{FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
  (hci : ConstInj PN)`. If `nonempty` is set, insert `[Nonempty FN]` before `hci`. -/
  | any (nonempty : Bool)

structure Manifest where
  theory : Name
  /-- Constants introduced by the embedded `theory` commands. -/
  declared : NameSet
  sources : Option Name
  order : Std.HashMap Name Nat
  options : Array (String × String)

def nameOfJson (j : Json) : Except String Name := do
  let parts ← j.getArr?
  parts.foldlM (init := Name.anonymous) fun n part =>
    match part with
    | .str s => pure (n.str s)
    | .num i => pure (n.num i.mantissa.toNat)
    | _ => throw "malformed name"

def readManifest (path : System.FilePath) : IO Manifest := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  IO.ofExcept do
    let theories ← (← json.getObjVal? "theories").getArr?
    let names ← theories.mapM fun t => do nameOfJson (← t.getObjVal? "name")
    let mut declared : NameSet := {}
    for t in theories do
      for n in ← (← t.getObjVal? "declared").getArr? do
        declared := declared.insert (← nameOfJson n)
    let mut order : Std.HashMap Name Nat := {}
    for n in ← (← json.getObjVal? "declarations").getArr? do
      order := order.insert (← nameOfJson n) order.size
    let options ← (← (← json.getObjVal? "options").getArr?).mapM fun o => do
      return (← (← o.getObjVal? "name").getStr?, ← (← o.getObjVal? "value").getStr?)
    let some theory := names[0]? | throw "no embedded theory"
    return { theory, declared, sources := names[1]?, order, options }

structure Context where
  env : Environment
  module : ModuleIdx
  manifest : Manifest

abbrev AuditM := ReaderT Context (Except String)

def isLocal (n : Name) : AuditM Bool := do
  return (← read).env.getModuleIdxFor? n == some (← read).module

/-- Follow local aliases such as `def T := «T».deep`. Preserve an explicit
`universalNegation` so the caller can check whether the predicate permits it. -/
partial def resolve (e : Expr) (fuel : Nat := 4) : AuditM Expr := do
  match e, fuel with
  | .const n [], fuel + 1 =>
    if ← isLocal n then
      if let some (.defnInfo d) := (← read).env.find? n then
        let v := d.value
        if v.isConst || (v.isAppOfArity universalNegation 1 && v.appArg!.isConst) then
          return ← resolve v fuel
    return e
  | .app f a, fuel + 1 =>
    if f.isConstOf universalNegation then return .app f (← resolve a fuel) else return e
  | _, _ => return e

/-- Require a local constant of the expected type recorded by the theory reader. -/
def declared (e : Expr) (type : Name) : AuditM (Option Name) := do
  let .const n [] := e | return none
  unless (← read).manifest.declared.contains n && (← isLocal n) do return none
  let some info := (← read).env.find? n | return none
  return if info.type.isConstOf type then some n else none

def describe (n : Name) : String := n.toString (escape := false)

/-- Read the canonical `PubConst PV` instance from `TraceResult.proof` so
concrete graph verdicts interpret public constants exactly as trace verdicts do. -/
def publicInstance : AuditM Expr := do
  let env := (← read).env
  let field := traceResult ++ `proof
  let some info := env.find? field | throw s!"the library has no {field}"
  if ← isLocal field then throw s!"{field} is not the library's"
  let found := info.type.find? fun e =>
    e.isAppOf holds && e.getAppNumArgs ≥ 3 && (e.getArg! 0).isConstOf freshValues &&
      (e.getArg! 1).isConstOf publicValues
  let some stmt := found | throw s!"{field} does not state Holds FV PV"
  let inst := stmt.getArg! 2
  if inst.hasLooseBVars then throw s!"{field} does not state Holds FV PV"
  return inst

/-- Match the full binder list against `Values` to exclude extra hypotheses.
Return the expected first three arguments of the predicate under those
binders (fresh type, public type and `PubConst` instance). -/
def valuesOf (type : Expr) : AuditM (Option (Values × Array Expr)) := do
  let rec types : Expr → Array Expr → Array Expr
    | .forallE _ t b _, acc => types b (acc.push t)
    | _, acc => acc
  let binders := types type #[]
  if binders.isEmpty then
    return some (.concrete, #[mkConst freshValues, mkConst publicValues, ← publicInstance])
  let decEq (i : Nat) := mkApp (mkConst ``DecidableEq [1]) (.bvar i)
  let common := #[mkSort 1, mkSort 1, mkApp (mkConst pubConst) (.bvar 0), decEq 2, decEq 2]
  let injective (pn pub : Nat) := mkApp2 (mkConst constInj) (.bvar pn) (.bvar pub)
  let n := binders.size
  let bound := #[Expr.bvar (n - 1), .bvar (n - 2), .bvar (n - 3)]
  if binders == common.push (injective 3 2) then
    return some (.any false, bound)
  if binders == (common.push (mkApp (mkConst ``Nonempty [1]) (.bvar 4))).push (injective 4 3) then
    return some (.any true, bound)
  return none

structure Verdict where
  lemma : Name
  text : String
  graph : Bool
  notes : Array String := #[]

def fail {α} (decl : Name) (reason : String) : AuditM α :=
  throw s!"{describe decl}: {reason}"

/-- `«T».«L».v.result : TraceResult «T».deep «T».«L».deep .v`. -/
def traceVerdict (decl : Name) (lem : Name) (v : String) (ctor : Name) (type : Expr) : AuditM Verdict := do
  let T := (← read).manifest.theory
  let theory := mkConst (T ++ `deep)
  let lemma := mkConst ((T ++ lem) ++ `deep)
  unless (← declared theory theoryType).isSome do
    fail decl s!"{describe (T ++ `deep)} is not the embedded theory"
  unless (← declared lemma lemmaType).isSome do
    fail decl s!"the embedded theory declares no lemma {describe lem}"
  unless type == mkApp3 (mkConst traceResult) theory lemma (mkConst ctor) do
    fail decl s!"expected exactly TraceResult {describe T}.deep {describe (T ++ lem)}.deep .{v}"
  return { lemma := lem, text := v, graph := false }

/-- Check that `Certified.E` provides trace coverage for the same theory,
variants and normal form as the negated graph verdict. Its `coverage` field
must cover every trace admissible under `theory.bookRestrictions`. -/
def covered (theory variants nd : Expr) : AuditM Bool := do
  let env := (← read).env
  let name := (← read).manifest.theory ++ `Certified.E
  let some (.thmInfo info) := env.find? name | return false
  unless ← isLocal name do return false
  let some (.any _, #[fn, pn, pub]) ← valuesOf info.type | return false
  let stmt := info.type.getForallBody
  unless stmt.isAppOfArity evidence 9 do return false
  let args := stmt.getAppArgs
  let .bvar i := pub | return false
  -- After `pub` come the two `DecidableEq` instances.
  unless args.extract 0 5 == #[fn, pn, pub, .bvar (i - 1), .bvar (i - 2)] do return false
  unless args[6]! == variants && args[8]! == nd do return false
  if args[5]!.hasLooseBVars then return false
  return Kernel.isDefEq env {} args[5]! (mkApp (mkConst bookRestrictions) theory) matches .ok true

/-- Check the definition of `V` against the forms documented at `variantFunctions`. -/
def variantsOfTheory (variants : Name) : AuditM Bool := do
  let some (.defnInfo info) := (← read).env.find? variants | return false
  let theory := mkConst ((← read).manifest.theory ++ `deep)
  let v := info.value
  if v.isAppOfArity rulesOf 1 then
    return (← resolve v.appArg!) == theory
  unless v.isAppOfArity ``Option.getD 3 && (v.getArg! 2).isAppOfArity ``List.nil 1 do return false
  let call := v.getArg! 1
  let some function := call.getAppFn.constName? | return false
  unless variantFunctions.contains function && !(← isLocal function) do return false
  let args := call.getAppArgs
  let numeral (e : Expr) := e.isRawNatLit || (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).isRawNatLit &&
    (e.getArg! 0).isConstOf ``Nat && (e.getArg! 2).isAppOfArity ``instOfNatNat 1)
  unless args.size ≥ 1 && (args.extract 1 args.size).all numeral do return false
  return (← resolve args[0]!) == theory

/-- Check the signature flags for the requested deduction normal form. -/
def normalFormOfTheory (nd : Name) (theory : Expr) : AuditM Bool := do
  let some conditions := normalForms.lookup nd | return false
  if ← isLocal nd then return false
  conditions.allM fun (field, expected) => do
    let value := mkApp (mkConst field) (mkApp (mkConst signature) theory)
    let expected := mkConst (if expected then ``Bool.true else ``Bool.false)
    return Kernel.isDefEq (← read).env {} value expected matches .ok true

/-- Match an `annotated` theorem against `statements` and validate its arguments. -/
def graphVerdict (decl : Name) (lem : Name) (type : Expr) : AuditM Verdict := do
  let T := (← read).manifest.theory
  let some (values, given) ← valuesOf type
    | fail decl "a statement on annotations under hypotheses the exporter does not write"
  let body := type.getForallBody
  let (negated, stmt) := match body.not? with
    | some inner => (true, inner)
    | none => (false, body)
  let some head := stmt.getAppFn.constName?
    | fail decl "not a statement on annotations that the audit knows"
  let some form := statements.find? fun s => s.head == head && s.negated == negated
    | fail decl s!"{if negated then "the negation of " else ""}{describe head} is not a statement on annotations that the audit knows"
  let arity := if form.labelled then 8 else 7
  unless stmt.getAppNumArgs == arity do fail decl "malformed statement on annotations"
  let args := stmt.getAppArgs
  let (theoryArg, variants, nd, lemmaArg) := (args[3]!, args[4]!, args[arity - 2]!, args[arity - 1]!)
  -- Labelled verdicts use the input theory but take their lemma from GeneratedSources.
  unless (← declared (← resolve theoryArg) theoryType) == some (T ++ `deep) do
    fail decl s!"the statement is not about the embedded theory {describe T}"
  let owner := if form.labelled then T ++ `Certified.GeneratedSources else T
  if form.labelled then
    unless (← read).manifest.sources == some owner do
      fail decl "a statement on labelled annotations without the theory GeneratedSources"
  let resolved ← resolve lemmaArg
  let (negation, lemmaConst) :=
    if resolved.isAppOfArity universalNegation 1 then (true, resolved.appArg!) else (false, resolved)
  unless (← declared lemmaConst lemmaType) == some ((owner ++ lem) ++ `deep) do
    fail decl s!"the statement is not about the lemma {describe lem} of {describe owner}"
  if negation && !form.negation then
    fail decl s!"{describe head} of a universal negation is not a statement that the audit knows"
  -- Check how V was computed. For labelled variants we check only
  -- that W is the local declaration with the expected name.
  unless variants.isConstOf (T ++ `Certified.V) && (← isLocal (T ++ `Certified.V)) do
    fail decl s!"the rule variants are not {describe T}.Certified.V"
  unless ← variantsOfTheory (T ++ `Certified.V) do
    fail decl s!"{describe T}.Certified.V is not defined from the rules of the embedded theory as the exporter defines it"
  if form.labelled then
    unless args[5]!.isConstOf (T ++ `Certified.W) && (← isLocal (T ++ `Certified.W)) do
      fail decl s!"the labelled variants are not {describe T}.Certified.W"
  let some ndName := nd.constName? | fail decl "the normal form is not one of the library's"
  unless ← normalFormOfTheory ndName (mkConst (T ++ `deep)) do
    fail decl s!"{describe ndName} is not the normal form for the builtins of the embedded theory"
  -- Match the actual arguments against the binder list checked above.
  unless args.extract 0 3 == given do
    fail decl "the statement is about values or an instance the exporter does not write"
  if negated then
    unless ← covered theoryArg variants nd do
      fail decl "the negation of a statement on annotations without a proof that every trace has a graph"
  let name := head.getString!
  let text := (if negated then "not " else "") ++ name ++ (if negation then " of the universal negation" else "")
  let mut notes := #[s!"normal form {ndName.getString!}"]
  if form.labelled then notes := notes.push "generated source lemma on the labelled rules"
  if let .any _ := values then notes := notes.push "for all value types with injective constants"
  return { lemma := lem, text, graph := true, notes }

/-- Check the name and type that `native_decide` gives a local axiom.
The type must be `e = true` for a closed Boolean expression `e`. The audit
relies on Lean’s native evaluation for the result. -/
def nativeAxiom (ax : AxiomVal) : Bool :=
  let named := match ax.name with
    | .str (.str (.str _ "_native") "native_decide") last => last.startsWith "ax"
    | _ => false
  named && !ax.isUnsafe && ax.type.isAppOfArity ``Eq 3 &&
    ax.type.getAppFn == mkConst ``Eq [1] &&
    (ax.type.getArg! 0).isConstOf ``Bool && (ax.type.getArg! 2).isConstOf ``Bool.true &&
    !ax.type.hasLooseBVars && !ax.type.hasFVar && !ax.type.hasMVar

/-- Collect direct dependencies from the declaration type and body, including opaque proofs. -/
def uses (info : ConstantInfo) (acc : Array Name) : Array Name :=
  let acc := info.type.foldConsts acc fun n acc => acc.push n
  match info.value? (allowOpaque := true) with
  | some v => v.foldConsts acc fun n acc => acc.push n
  | none => match info with
    | .inductInfo val => acc ++ val.ctors
    | .recInfo val => acc ++ val.all
    | _ => acc

/-- Check the transitive dependencies of imported constants against `axioms`. -/
def importedAxioms (env : Environment) (roots : Array Name) : Except String Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw s!"unknown constant {describe n}"
    if info matches .axiomInfo _ then
      unless axioms.contains n do throw s!"unexpected axiom {describe n}"
    todo := uses info todo

def audit (file : String) : AuditM String := do
  let env := (← read).env
  let manifest := (← read).manifest
  let T := manifest.theory
  let constants := env.header.moduleData[(← read).module.toNat]!.constants
  let mut imported : Array Name := #[]
  let mut verdicts : Array (Nat × Verdict) := #[]
  for info in constants do
    let name := info.name
    if info.isUnsafe || info.isPartial then throw s!"unsafe declaration {describe name}"
    if (Compiler.getImplementedBy? env name).isSome || isExtern env name then
      throw s!"{describe name} replaces the compiled code of a definition"
    if let .axiomInfo ax := info then
      unless nativeAxiom ax do throw s!"unexpected axiom {describe name}"
    -- Collect dependencies even from unused helpers. Since this loop
    -- visits every local declaration, only imports need a separate traversal.
    imported := uses info imported
    -- Check verdict names first, then look for verdict types under other names.
    let position := manifest.order.getD name manifest.order.size
    let mut counted := false
    match name with
    | .str (.str (.str theory lem) v) "result" =>
      if let some ctor := traceVerdicts.lookup v then
        if theory == T then
          unless info matches .thmInfo _ do fail name "a verdict that is no theorem"
          verdicts := verdicts.push (position, ← traceVerdict name (.mkSimple lem) v ctor info.type)
          counted := true
    | .str (.str certified lem) "annotated" =>
      if certified == T ++ `Certified then
        unless info matches .thmInfo _ do fail name "a verdict that is no theorem"
        verdicts := verdicts.push (position, ← graphVerdict name (.mkSimple lem) info.type)
        counted := true
    | _ => pure ()
    unless counted do
      let stated := info.type.getForallBody
      if let some head := (stated.not?.getD stated).getAppFn.constName? then
        if head == traceResult || statements.any (·.head == head) then
          fail name s!"states {describe head} under a name that is no verdict"
  importedAxioms env (← imported.filterM fun n => return !(← isLocal n))
  if verdicts.isEmpty then throw "no certificate verdicts found"
  let sorted := verdicts.qsort (·.1 < ·.1) |>.map (·.2)
  let count := if sorted.size == 1 then "1 verdict" else s!"{sorted.size} verdicts"
  let mut report := s!"Lean accepted {file} ({count} on theory {describe T} audited)\n"
  for v in sorted do
    let level := if v.graph then "graph-level" else "trace-level"
    report := report ++ s!"  {describe v.lemma}: {v.text} ({"; ".intercalate (level :: v.notes.toList)})\n"
  for (name, value) in manifest.options do
    report := report ++ s!"  option {name} {value}\n"
  return report

end CertificateAudit

def main (args : List String) : IO UInt32 := do
  let [out, file] := args
    | IO.eprintln "usage: audit_certificate.lean OUT_DIR FILE.lean"; return 2
  try
    let manifest ← CertificateAudit.readManifest (System.FilePath.mk out / "manifest.json")
    initSearchPath (← findSysroot) [out]
    let env ← importModules #[{ module := `Certificate }] {}
    let some module := env.getModuleIdx? `Certificate | throw <| IO.userError "module not loaded"
    IO.print (← IO.ofExcept <| CertificateAudit.audit file |>.run { env, module, manifest })
    return 0
  catch e =>
    IO.eprintln s!"{file}: error: certificate audit: {e}"
    return 1
