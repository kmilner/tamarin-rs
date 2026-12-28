import Lean

/-!
# Certificate syntax and compilation

`lean_checker.sh check` uses this gate to check the header before loading
imports and each command before elaborating it. The order matters. A command
that introduces syntax or installs an elaborator could change how Lean
interprets the rest of the file.

    lean --run certificate_gate.lean FILE.lean OUT_DIR

On success the gate writes `Certificate.olean` and `manifest.json` to
`OUT_DIR`. The manifest identifies the constants introduced by each theory
and records declaration order and selected options. A separate process
runs `audit_certificate.lean` on these files to check the verdicts.

    lean --run certificate_gate.lean --syntax-only FILE.lean

Use this mode to find syntax missing from the tables below when the exporter
changes. It processes the header and elaborates scope commands (`namespace`,
`end` and `open`) so it can parse subsequent commands. It skips the proofs
and the audit.
-/

open Lean Elab

namespace CertificateGate

/-- The modules a certificate may import. -/
def imports : List Name := [
  `Tamarin.DSL,
  `TamarinCertCore.Version,
  `TamarinCertCore.TraceResult,
  `TamarinCertCore.Annotated,
  `TamarinCertCore.Redundant,
  `TamarinCertCore.Vacuity,
  `TamarinCertCore.NatReplay,
  `TamarinCert.Report,
  `TamarinCert.SourceLabels,
  `TamarinCert.Algebra.Numeric,
  `TamarinShared.DSL.Sources,
  `TamarinDyLean.Replay.Semantics,
  `TamarinDyLean.Cert.NatOrder,
  `TamarinDyLean.Cert.RuleInvariant,
  `TamarinDyLean.Cert.ActionOrigin,
  `TamarinDyLean.Cert.GraphReplay]

/-- Require a relative path with no empty, `.` or `..` components. -/
def safeRelative (p : String) : Bool :=
  !(System.FilePath.mk p).isAbsolute && p != "" &&
    (p.splitOn "/").all fun c => c != "" && c != "." && c != ".."

/-- Model options precede the first theory. Proof options follow it. -/
inductive Place where
  | model
  | proofs
  deriving BEq

/-- Each entry specifies where an option may appear and how to validate its
value. The same checks apply to scoped options inside terms and tactics. -/
def options : List (Name × Place × (Syntax → Bool)) := [
  (`tamarin.corpusLemmas, .model, (· matches .atom _ "true")),
  (`tamarin.certifyRedundantKU, .model, (· matches .atom _ "true")),
  (`tamarin.graphData, .model, (· matches .atom _ "true")),
  (`tamarin.flags, .model, (·.isStrLit?.isSome)),
  (`tamarin.includeDir, .model, fun v => v.isStrLit?.any safeRelative),
  (`maxRecDepth, .proofs, (·.isNatLit?.isSome)),
  (`maxHeartbeats, .proofs, (·.isNatLit?.isSome))]

/-- Model options to include in the audit report. -/
def reported : List Name :=
  [`tamarin.flags, `tamarin.certifyRedundantKU, `tamarin.graphData]

/-- Identify library commands by their first token because Lean generates
syntax names for `elab` commands. `checkCommand` also checks the namespace
of the syntax kind. Model commands must precede the first declaration. -/
def libraryCommands : List (String × Place) := [
  ("#tamarin_certificate_version", .model),
  ("#tamarin_sources", .model),
  ("#end_spthy", .model),
  ("#tamarin_dylean", .proofs),
  ("#tamarin_model_correspondence", .proofs)]

/-- An `#include` in the embedded theory. -/
def includeKind : SyntaxNodeKind := `Tamarin.DSL.iInclude

/-- After the first theory, `open` may refer to these library namespaces
or to the certificate’s own namespaces. -/
def openable : List Name := [
  `Tamarin.Semantics, `Tamarin.Cert, `Tamarin.Cert.Builder, `Tamarin.Cert.Algebra,
  `Tamarin.Cert.NormalForm, `DY, `Tamarin]

/-- The exporter uses `TamarinReplay_` for replays when the theory itself
is called `TamarinReplay`. -/
def replayRoots : List Name := [`TamarinReplay, `TamarinReplay_]

/-- Every node in a declaration must match one of the four tables below.
Checking nested terms and tactics rules out constructs such as `by_elab`
and `run_tac` even inside an otherwise ordinary proof. -/
def declarationKinds : List SyntaxNodeKind := [
  nullKind, groupKind, identKind, strLitKind, numLitKind, charLitKind, fieldIdxKind, hygieneInfoKind,
  ``Parser.Command.declaration, ``Parser.Command.declModifiers, ``Parser.Command.docComment,
  ``Parser.Command.commentBody, ``Parser.Command.definition, ``Parser.Command.theorem,
  ``Parser.Command.declId, ``Parser.Command.optDeclSig, ``Parser.Command.declSig,
  ``Parser.Command.declValSimple, ``Parser.Termination.suffix]

def termKinds : List SyntaxNodeKind := [
  ``Parser.Term.app, ``Parser.Term.paren, ``Parser.Term.hygienicLParen, ``Parser.Term.tuple,
  ``Parser.Term.typeSpec, ``Parser.Term.typeAscription, ``Parser.Term.type, ``Parser.Term.hole,
  ``Parser.Term.dotIdent, ``Parser.Term.proj, ``Parser.Term.explicit, ``Parser.Term.namedArgument,
  ``Parser.Term.instBinder, ``Parser.Term.implicitBinder, ``Parser.Term.explicitBinder,
  ``Parser.Term.fun, ``Parser.Term.basicFun, ``Parser.Term.anonymousCtor, ``Parser.Term.nomatch,
  ``Parser.Term.byTactic, ``Parser.Term.structInst, ``Parser.Term.structInstFields,
  ``Parser.Term.structInstField, ``Parser.Term.structInstLVal, ``Parser.Term.structInstFieldDef,
  ``Parser.Term.optEllipsis, ``Parser.Term.letDecl, ``Parser.Term.letIdDecl, ``Parser.Term.letId,
  ``Parser.Term.letConfig, ``Lean.cdot, ``Lean.cdotTk, ``Lean.binderIdent,
  ``«term[_]», ``«term_::_», ``«term_=_», ``«term_×_», ``«term_>>=_», ``«term_++_», ``«term¬_»,
  ``«term_∧_», ``Lean.«term∀__,_», ``Lean.«binderPred∈_»]

def tacticKinds : List SyntaxNodeKind := [
  ``Parser.Tactic.tacticSeq, ``Parser.Tactic.tacticSeq1Indented, ``Parser.Tactic.paren,
  ``Parser.Tactic.«tactic_<;>_», ``Parser.Tactic.first, ``Parser.Tactic.tacticRepeat_,
  ``Parser.Tactic.nativeDecide, ``Parser.Tactic.decide, ``Parser.Tactic.optConfig,
  ``Parser.Tactic.configItem, ``Parser.Tactic.posConfigItem,
  ``Parser.Tactic.exact, ``Parser.Tactic.apply, ``Parser.Tactic.tacticRfl, ``Parser.Tactic.intro,
  ``Parser.Tactic.constructor, ``Parser.Tactic.tacticHave__, ``Parser.Tactic.obtain,
  ``Parser.Tactic.rcasesPatMed, ``Parser.Tactic.rcasesPatLo, ``Parser.Tactic.rcasesPat.one,
  ``Parser.Tactic.rcasesPat.tuple, ``Parser.Tactic.simp, ``Parser.Tactic.simpLemma,
  ``Parser.Tactic.location, ``Parser.Tactic.locationHyp, ``Parser.Tactic.unfold,
  ``Parser.Tactic.split, ``Parser.Tactic.contradiction, ``Parser.Tactic.assumption,
  ``Parser.Tactic.fail, ``Parser.Tactic.rwSeq, ``Parser.Tactic.rwRuleSeq, ``Parser.Tactic.rwRule]

/-- The tactics of the checker library. -/
def libraryTactics : List SyntaxNodeKind := [
  `tacticCertify_nat_order__]

structure Theory where
  name : Name
  /-- Every constant that the `theory` command declared. -/
  declared : Array Name
  deriving Inhabited

structure State where
  /-- The input theory followed by the optional generated source theory. -/
  theories : Array Theory := #[]
  /-- Directory where `#tamarin_sources` writes the embedded include files. -/
  sources : Option String := none
  /-- Directory where the theory reader looks for includes. -/
  includeDir : Option String := none
  /-- The first `def` or `theorem` closes the model section. -/
  proofs : Bool := false
  /-- Fully qualified declaration names in source order. -/
  declarations : Array Name := #[]
  options : Array (Name × String) := #[]
  /-- Policy violations collected in `--syntax-only` mode. -/
  findings : Array String := #[]

structure Context where
  input : Parser.InputContext
  syntaxOnly : Bool

abbrev GateM := ReaderT Context <| StateRefT State IO

def position (stx : Syntax) : GateM String := do
  let input := (← read).input
  let p := input.fileMap.toPosition (stx.getPos?.getD 0)
  return s!"{input.fileName}:{p.line}:{p.column}"

/-- Stop at the first violation unless `--syntax-only` requests all findings. -/
def refuse (stx : Syntax) (reason : String) : GateM Unit := do
  let message := s!"{← position stx}: error: not a generated certificate: {reason}"
  if (← read).syntaxOnly then
    modify fun s => { s with findings := s.findings.push message }
  else
    throw <| IO.userError message

def allowedKinds : NameSet :=
  (declarationKinds ++ termKinds ++ tacticKinds ++ libraryTactics).foldl (·.insert ·) {}

/-- Extract the option name, value and remaining syntax from any form of
`set_option`. Keep the body of `in` so the gate can check it recursively. -/
def optionOf? (stx : Syntax) : Option (Syntax × Syntax × Array Syntax) :=
  match stx with
  | .node _ (.str _ "set_option") args => do
    let i ← (List.range args.size).find? fun i => i ≥ 2 && !(args[i]!.isOfKind nullKind)
    return (args[1]!, args[i]!, args.extract (i + 1) args.size)
  | _ => none

def checkOption (stx : Syntax) (place : Place) : GateM Unit := do
  let some (name, value, _) := optionOf? stx | refuse stx "malformed set_option"
  let id := name.getId.eraseMacroScopes
  match options.find? (·.1 == id) with
  | none => refuse stx s!"option {id} is not one the exporter sets"
  | some (_, expected, valid) =>
    unless expected == place do
      refuse stx s!"option {id} is set {if place == .model then "before" else "after"} the embedded theory"
    unless valid value do
      refuse stx s!"option {id} has a value the exporter does not write"

/-- Check the entire declaration, including options scoped to a single
term or tactic. -/
partial def checkTree (stx : Syntax) : GateM Unit := do
  match stx with
  | .missing => refuse stx "incomplete syntax"
  | .node _ kind args =>
    if let some (_, _, body) := optionOf? stx then
      checkOption stx .proofs
      body.forM checkTree
    else if allowedKinds.contains kind then
      args.forM checkTree
    else
      refuse stx s!"syntax {kind} is not written by the exporter"
      -- In syntax-only mode, report violations inside this node too.
      args.forM checkTree
  | _ => pure ()

/-- Does this name belong to a theory or replay namespace? -/
def ownNamespace (ns : Name) : GateM Bool := do
  let root := ns.getRoot
  return (← get).theories.any (·.name == root) ||
    (replayRoots.contains root && ns.getNumParts ≥ 2)

/-- Check a plain `def` or `theorem` and record its fully qualified name
for the audit report. -/
def checkDeclaration (stx : Syntax) (currNamespace : Name) : GateM Unit := do
  let modifiers := stx[0]
  -- Skip slot zero, which holds the optional doc comment.
  for i in [1:modifiers.getNumArgs] do
    unless modifiers[i].getNumArgs == 0 do
      refuse modifiers[i] "a declaration with a modifier or an attribute"
  let decl := stx[1]
  unless decl.isOfKind ``Parser.Command.definition || decl.isOfKind ``Parser.Command.theorem do
    refuse decl s!"{decl.getKind} is not a def or a theorem"
    return
  let declId := decl[1]
  unless declId.isOfKind ``Parser.Command.declId && declId[1].getNumArgs == 0 do
    refuse declId "a declaration with universe parameters"
  if decl.isOfKind ``Parser.Command.definition then
    unless decl[4].getNumArgs == 0 do refuse decl[4] "a definition with a deriving clause"
  if (← get).theories.isEmpty then
    refuse stx "a declaration before the embedded theory"
  checkTree stx
  let name := declId[0].getId
  let full := match name with
    | .str .anonymous _ => currNamespace ++ name
    | _ => if name.getRoot == `_root_ then name.replacePrefix `_root_ .anonymous else currNamespace ++ name
  unless ← ownNamespace full do
    refuse declId s!"{full} is outside the namespaces of the module"
  modify fun s => { s with proofs := true, declarations := s.declarations.push full }

/-- Read the leading token of a library command. -/
def leadingText (stx : Syntax) : Option String :=
  match stx with
  | .node _ _ args => args[0]?.bind fun
    | .atom _ text => some text.trimAscii.toString
    | _ => none
  | _ => none

inductive Action where
  | elaborate
  /-- Record the constants introduced by this theory after elaboration. -/
  | theory
  | stop

/-- Check the command against the current namespace and model state before elaboration. -/
partial def checkCommand (stx : Syntax) (currNamespace : Name) : GateM Action := do
  let kind := stx.getKind
  let place : Place := if (← get).proofs then .proofs else .model
  if kind == ``Parser.Command.eoi then return .stop
  if kind == `Tamarin.DSL.theoryCmd then
    if (← get).proofs then refuse stx "a theory after the declarations of the module"
    if (← get).theories.size ≥ 2 then refuse stx "a third embedded theory"
    -- Resolve includes in the directory populated by `#tamarin_sources`.
    if (stx.find? (·.isOfKind includeKind)).isSome && !((← get).sources.isSome && (← get).sources == (← get).includeDir) then
      refuse stx "a theory that includes a file without the recorded text of its includes"
    return .theory
  if kind == ``Parser.Command.declaration then
    checkDeclaration stx currNamespace
    return .elaborate
  if kind == ``Parser.Command.set_option then
    checkOption stx (if (← get).theories.isEmpty then .model else .proofs)
    if let some (name, value, _) := optionOf? stx then
      let id := name.getId.eraseMacroScopes
      if id == `tamarin.includeDir then modify fun s => { s with includeDir := value.isStrLit? }
      if reported.contains id then
        let text := (value.isStrLit?.map (·.quote)).getD "true"
        modify fun s => { s with options := s.options.push (id, text) }
    return .elaborate
  if kind == ``Parser.Command.in then
    -- Allow nested `set_option … in` wrappers only around a declaration.
    unless stx[0].isOfKind ``Parser.Command.set_option do
      refuse stx[0] s!"`{stx[0].getKind} … in` in front of a command; the exporter writes only set_option there"
    checkOption stx[0] .proofs
    match ← checkCommand stx[2] currNamespace with
    | .elaborate =>
      unless stx[2].isOfKind ``Parser.Command.declaration || stx[2].isOfKind ``Parser.Command.in do
        refuse stx[2] "an option in front of a command that is no declaration"
    | _ => refuse stx[2] "an option in front of a command that is no declaration"
    return .elaborate
  if kind == ``Parser.Command.namespace then
    let ns := currNamespace ++ stx[1].getId
    unless ← ownNamespace ns do
      refuse stx s!"namespace {ns} is not one of the module"
    return .elaborate
  if kind == ``Parser.Command.end then return .elaborate
  if kind == ``Parser.Command.open then
    let decl := stx[1]
    let ids ← if decl.isOfKind ``Parser.Command.openSimple then pure decl[0].getArgs
      else if decl.isOfKind ``Parser.Command.openOnly then pure #[decl[0]]
      else do refuse decl s!"{decl.getKind} is not a form of open the exporter writes"; pure #[]
    for id in ids do
      let ns := id.getId
      let ns := if ns.getRoot == `_root_ then ns.replacePrefix `_root_ .anonymous else ns
      if (← get).theories.isEmpty then
        unless ns == `Tamarin.DSL do refuse id s!"open {ns} before the embedded theory"
      else unless openable.contains ns || (← ownNamespace ns) do
        refuse id s!"open {ns}: not a namespace the exporter opens"
    return .elaborate
  if kind == ``Parser.Command.printAxioms then return .elaborate
  if let some text := leadingText stx then
    if let some (_, expected) := libraryCommands.find? (·.1 == text) then
      -- A matching token alone does not identify a library command.
      let library := kind.getRoot == `Tamarin || kind.getRoot == `TamarinDyLean ||
        kind.getRoot == `TamarinCert
      if library then
        if expected == .model && place == .proofs then
          refuse stx s!"{text} after the declarations of the module"
        if expected == .proofs && (← get).theories.isEmpty then
          refuse stx s!"{text} before the embedded theory"
        if text == "#tamarin_sources" then modify fun s => { s with sources := stx[1].isStrLit? }
        if text == "#tamarin_dylean" then
          -- Bind the replay to the input theory and keep it in a replay namespace.
          let model := stx[3].getId
          unless stx[1].getId == (← get).theories[0]!.name ++ `deep &&
              replayRoots.contains model.getRoot && model.getNumParts ≥ 2 do
            refuse stx "a replay model of another theory or outside the replay namespace"
        return .elaborate
  refuse stx s!"command {kind} is not written by the exporter"
  return .elaborate

/-- Compare snapshots before and after a theory command to identify its constants. -/
def localConstants (env : Environment) : NameSet :=
  env.constants.map₂.foldl (fun s n _ => s.insert n) {}

def nameJson (n : Name) : Json :=
  .arr <| n.components.toArray.map fun
    | .num _ i => .num i
    | c => .str (c.toString (escape := false))

def printMessages (state : Command.State) : IO (Command.State × Bool) := do
  let mut failed := false
  for message in state.messages.toList do
    if message.severity == .error then failed := true
    IO.eprint (← message.toString)
  return ({ state with messages := {} }, failed)

unsafe def run (file : String) (out? : Option System.FilePath) : IO UInt32 := do
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let ctx : Context := { input, syntaxOnly := out?.isNone }
  let stateRef ← IO.mkRef ({} : State)
  let gate' (x : GateM Action) : IO Action := x ctx stateRef
  let (header, parserState, messages) ← Parser.parseHeader input
  if messages.hasErrors then
    for message in messages.toList do IO.eprint (← message.toString)
    return 1
  -- Check the header before `processHeader` loads any imports.
  let headerStx : Syntax := header
  unless headerStx[0].getNumArgs == 0 && headerStx[1].getNumArgs == 0 do
    discard <| gate' do refuse headerStx "a module or prelude header"; return .stop
  for stx in headerStx[2].getArgs do
    let module := stx[4].getId
    let plain := stx[0].getNumArgs == 0 && stx[1].getNumArgs == 0 && stx[3].getNumArgs == 0
    unless plain && imports.contains module do
      discard <| gate' do refuse stx s!"import {module} is not one the exporter writes"; return .stop
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let (env, messages) ← processHeader header {} messages input (mainModule := `Certificate)
  if messages.hasErrors then
    for message in messages.toList do IO.eprint (← message.toString)
    return 1
  let mut command := Command.mkState env messages {}
  let mut parser := parserState
  let mut failed := false
  repeat
    let scope := command.scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := command.env, options := scope.opts,
      currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (stx, parser', messages) := Parser.parseCommand input pmctx parser command.messages
    command := { command with messages }
    if messages.hasErrors then
      -- Stop on parse errors so parser recovery cannot silently skip input.
      discard <| printMessages command
      IO.eprintln s!"{file}: error: not a generated certificate: Lean cannot parse it"
      return 1
    let action ← gate' (checkCommand stx scope.currNamespace)
    if action matches .stop then break
    let before := localConstants command.env
    let scoping := stx.isOfKind ``Parser.Command.namespace || stx.isOfKind ``Parser.Command.end ||
      stx.isOfKind ``Parser.Command.open
    if out?.isSome || scoping then
      let cmdCtx : Command.Context := {
        cmdPos := parser.pos, fileName := input.fileName, fileMap := input.fileMap,
        snap? := none, cancelTk? := none }
      match ← (Command.elabCommandTopLevel stx cmdCtx).run command |>.toIO' with
      | .ok (_, next) => command := next
      | .error e =>
        IO.eprintln s!"{file}: error: {← e.toMessageData.toString}"
        return 1
      if out?.isSome then
        let (next, errors) ← printMessages command
        command := next
        failed := failed || errors
      else
        -- Skipped theory commands leave some namespaces undefined in syntax-only mode.
        command := { command with messages := {} }
    if action matches .theory then
      let after := localConstants command.env
      let declared := after.foldl (fun acc n => if before.contains n then acc else acc.push n) #[]
      let theories := declared.filter fun n =>
        (n matches .str _ "deep") &&
          (command.env.find? n).any (·.type.isConstOf `Tamarin.Semantics.Theory)
      discard <| gate' do
        if out?.isSome && !failed then
          let known := (← get).theories
          let first := known.isEmpty
          match theories with
          | #[deep] =>
            let name := deep.getPrefix
            -- Only generated source lemmas use a second theory. Its
            -- namespace must be nested under the input theory.
            let expected := if first then name.getNumParts == 1 && scope.currNamespace.isAnonymous
              else name == known[0]!.name ++ `Certified.GeneratedSources
            unless expected do refuse stx s!"an embedded theory in the namespace {name}"
            modify fun s => { s with theories := s.theories.push { name, declared } }
          | _ => refuse stx "a theory command that does not declare one theory"
        else
          -- Fall back to the parsed name when elaboration was skipped or failed.
          let name := scope.currNamespace ++ stx[1].getId
          modify fun s => { s with theories := s.theories.push { name, declared := #[] } }
        return .elaborate
    parser := parser'
  let state ← stateRef.get
  match out? with
  | none =>
    for finding in state.findings do IO.println finding
    IO.println s!"{file}: {state.findings.size} findings (syntax only: this is no check of the certificate)"
    return if state.findings.isEmpty then 0 else 1
  | some out =>
    if failed then return 1
    unless command.scopes.length == 1 do
      IO.eprintln s!"{file}: error: not a generated certificate: a namespace is not closed"
      return 1
    if state.theories.isEmpty then
      IO.eprintln s!"{file}: error: not a generated certificate: no embedded theory"
      return 1
    writeModule command.env (out / "Certificate.olean")
    let manifest := Json.mkObj [
      ("theories", .arr <| state.theories.map fun t => Json.mkObj [
        ("name", nameJson t.name), ("declared", .arr (t.declared.map nameJson))]),
      ("declarations", .arr (state.declarations.map nameJson)),
      ("options", .arr <| state.options.map fun (n, v) => Json.mkObj [
        ("name", .str n.toString), ("value", .str v)])]
    IO.FS.writeFile (out / "manifest.json") manifest.compress
    return 0

end CertificateGate

unsafe def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--syntax-only", file] => CertificateGate.run file none
    | [file, out] => CertificateGate.run file (some out)
    | _ =>
      IO.eprintln "usage: certificate_gate.lean [--syntax-only] FILE.lean [OUT_DIR]"
      return 2
  catch e =>
    IO.eprintln e
    return 1
