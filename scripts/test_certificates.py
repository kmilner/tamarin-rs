"""Check the Rust prover's verdicts against the Lean checker."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

FIXTURES = Path(__file__).resolve().parents[1] / "crates/tamarin-prover/tests/fixtures/certify"
SUMMARY = re.compile(r"^  (\S+) \((all-traces|exists-trace)\): (.+) \((\d+) steps?\)$", re.M)
CHECKER = Path(__file__).resolve().with_name("lean_checker.sh")
# Parse the acceptance line and each verdict separately so we can check the count.
ACCEPTED = re.compile(r"^Lean accepted .* \((\d+) verdicts? on theory (\S+) audited\)$", re.M)
REPORT = re.compile(r"^  (\S+): (.+) \((trace|graph)-level(?:; [^()]*)?\)$", re.M)
# The declarations these inputs must produce, independently of the export.
CLAIMS = {
    # The syntax gate rejects spthy comments before the theory declaration.
    "HeaderComment": ("unique.certified",),
    "Never": ("unique.certified", "never_start.attack", "some_go.certified", "twice.noTrace"),
    "Bilinear": ("bilateral.certified", "noninvertible.certified"),
    "DHExp": ("exponent_secret.certified", "gen_unique.certified"),
    "TamarinReplay": ("some.certified", "none.certified"),
    "RuleInvariant": ("digest.certified", "origin.certified", "unique.certified", "history.certified"),
    "Columns": ("digest.certified", "inside.certified"),
    "OriginOrder": ("distinct.noTrace",),
    "NatReplay": ("grows.certified", "predecessor.certified", "origin.certified", "consequence.certified"),
    "CounterGrowth": ("distinct.certified",),
    "SharedTrace": ("Certified.hidden.annotated", "ordinary.certified"),
    "Constructors": ("pair.certified", "duplicate.certified", "reverse.certified"),
    "Arithmetic": ("transitive.certified", "scaled.certified", "tight.certified", "Certified.hidden.annotated"),
    "ActionOrigin": ("other_seen.noTrace",),
    "NumericTraces": (
        "unreachable.noTrace", "first.certified", "repeated.noTrace", "follows.certified",
        "later.noTrace", "fresh_public.noTrace", "below_one.noTrace",
    ),
    "NatOrder": ("ordered.certified", "non_numeric.certified", "hash.certified"),
    "Comparisons": (
        "chain.certified", "positive.certified", "offset.certified", "narrow.certified",
        "lower.certified", "inverse.certified", "cancel.certified", "minimum.certified",
    ),
    "Negative": ("Certified.hidden.annotated",),
    "NatSplit": ("difference.certified", "refine.certified", "Certified.hidden.annotated"),
    "EventOrder": ("direct.certified", "origin.certified", "via_origin.certified"),
    "SubtermEquality": ("part.certified",),
    "SubtermExclusion": ("Certified.secret.annotated",),
    "TraceChain": ("unique.certified", "direct.certified", "origin.certified",
                   "corollary.certified", "consequence.certified", "Certified.hidden.annotated"),
    "Annotated": ("Certified.prior_knowledge.annotated", "prior_input.certified"),
    "Decrypt": ("secret.attack",),
    "Independent": ("unique.certified", "at_most_one.certified"),
    "RedundantKU": ("ordinary.certified", "Certified.internal.annotated"),
    "Conditional": ("impossible.noTrace", "safety.certified"),
    # Trace witnesses: deduction recipes and the recovery of rule instances.
    "TraceDestructors": (
        "sent_secret.attack", "got_sent.certified", "hashed.certified",
        "nested_secret.attack", "boxed_secret.attack",
    ),
    "TraceExponents": (
        "agreed.certified", "agreed_secret.attack", "base_secret.attack",
        "product_secret.attack", "inverse_secret.certified", "paired_secret.attack",
    ),
    "TraceMultisets": (
        "one_secret.attack", "two_secret.attack", "locked_secret.attack", "forward.certified",
        "backward.certified", "overlap.certified", "remainder.certified",
    ),
    "TraceInputs": (
        "fresh.certified", "named.certified", "compared.certified",
        "compared_twice.certified", "third.certified",
    ),
}
VERDICT = {
    "certified": "verified",
    "annotated": "verified",
    "attack": "falsified - found trace",
    "noTrace": "falsified - no trace found",
}


def graph_claim(theory, lemma, quantifier, status, witness=None):
    """Check the proposition behind .annotated against the original DSL lemma."""
    target = f"{theory}.{lemma}.deep"
    graph = f"FV PV {theory}.deep {theory}.Certified.V NDSpec.std"
    decl = f"{theory}.Certified.{lemma}.annotated"
    inj = "(fun _ _ h => String.toByteArray_inj.1 h)"
    q = "allTraces" if quantifier == "all-traces" else "existsTrace"
    # universalNegation overwrites the quantifier, so check the original too.
    check = f"example : {target}.traceQuantifier = .{q} := rfl\n"
    if (quantifier, status) == ("all-traces", "verified"):
        return check + f"example : HoldsOnAnnotations {graph} {target} := {decl} {inj}\n"
    if (quantifier, status) == ("exists-trace", "falsified - no trace found"):
        return check + f"example : HoldsOnAnnotations {graph} (universalNegation {target}) := {decl} {inj}\n"
    if (quantifier, status) == ("exists-trace", "verified") and witness:
        return check + f"example : {witness} {graph} {target} := {decl}\n"
    if (quantifier, status) == ("all-traces", "falsified - found trace"):
        return check + f"""example : ¬ HoldsOnRestrictedAnnotations {graph} {target} := {decl}
example : ∃ tr : Trace FV PV {theory}.deep.sig.equations,
    {theory}.deep.bookRestrictions.IsAdmissibleTrace tr ∧
    ∃ dg, Represents {theory}.deep {theory}.Certified.V .std tr dg ∧
      ¬ Models {theory}.deep.sig (dg.trace {theory}.deep.sig.equations) {target}.formula := by
  have ev := {theory}.Certified.E (FN := FV) (PN := PV) {inj}
  exact counterexample_of_not_restricted (L := {target}) rfl ev.coverage {decl}
"""
    sys.exit(f"Unexpected graph verdict for {theory}.{lemma}: {quantifier}, {status}")


def run_lean(cert, extra=None):
    command = [CHECKER, "check", cert] if extra is None else [CHECKER, "examine", cert, extra]
    return subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def check_module(cert, expected, claims=None):
    """Check the reported verdicts and any additional Lean claims.

    Keep the exported certificate intact. A separate module imports it
    to check the fixture’s claims about its declarations.
    """
    extra = None
    if claims is not None:
        extra = cert.with_name(cert.stem + "Claims.lean")
        extra.write_text(claims)
    result = run_lean(cert, extra)
    if result.returncode:
        sys.exit(result.stdout)
    accepted = ACCEPTED.findall(result.stdout)
    if len(accepted) != 1:
        sys.exit(f"Expected one acceptance for {cert.name}\n{result.stdout}")
    count, theory = accepted[0]
    # All graph predicates share the same public theorem name for a given lemma.
    names = [f"{theory}.Certified.{lemma}.annotated" if level == "graph" else f"{theory}.{lemma}.{verdict}"
             for lemma, verdict, level in REPORT.findall(result.stdout)]
    if sorted(names) != sorted(expected) or int(count) != len(expected):
        sys.exit(f"Expected verdicts {expected}, got {names}\n{result.stdout}")


def expect_rejection(cert, *diagnostics):
    result = run_lean(cert)
    if not result.returncode or not all(text in result.stdout for text in diagnostics):
        sys.exit(f"{cert.name}: expected Lean rejection with {diagnostics}\n{result.stdout}")


def compare_export(prover, source, cert, *flags, unfinished=False):
    """Require the same ordered lemma names, quantifiers, verdicts and step counts."""
    proof = subprocess.check_output([prover, *flags, "--prove", source], text=True)
    export = subprocess.run([prover, *flags, "--cert", cert, source], text=True, capture_output=True)
    if export.returncode and not unfinished:
        sys.exit(f"{source.name}: certificate generation failed\n{export.stderr}")
    results = SUMMARY.findall(proof)
    actual = SUMMARY.findall(export.stdout)
    if not results or results != actual:
        sys.exit(f"{source.name}: --prove gave {results}, --cert gave {actual}\n{export.stderr}")
    if unfinished and (not export.returncode or cert.exists() or any(
        status != "analysis cannot be finished" for _, _, status, _ in results
    )):
        sys.exit(f"Expected an unfinished search to fail export\n{export.stderr}")
    return results


def check_fixture(prover, work, theory):
    source = FIXTURES / f"{theory}.spthy"
    cert = work / f"{theory}.lean"
    unfinished = theory == "Unfinishable"
    results = compare_export(prover, source, cert, unfinished=unfinished)
    if unfinished:
        print(f"{theory}: refused to certify unfinished searches")
        return

    # The Lean namespace comes from the declaration, not the filename.
    module = re.search(r"^theory\s+(\w+)", source.read_text(), re.M)[1]
    expected = [f"{module}.{claim}" for claim in CLAIMS[theory]]
    verdicts = sorted((lemma, status) for lemma, _, status, _ in results)
    if verdicts != sorted((n.split(".")[-2], VERDICT[n.split(".")[-1]]) for n in expected):
        sys.exit(f"Unexpected verdicts for {theory}: {verdicts}")

    # Specify each expected trace result independently of the generated types.
    # A proof of an arbitrary Holds proposition cannot fill this obligation.
    claims = "import Certificate\n"
    if theory == "Never":
        claims += "import TamarinCertCore.Redundant\n"
    for name in expected:
        lemma, verdict = name.split(".")[-2:]
        if verdict == "annotated":
            claims += "\nopen Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm\n"
            quantifier, status = next((q, s) for n, q, s, _ in results if n == lemma)
            claims += graph_claim(module, lemma, quantifier, status)
        else:
            claims += (
                f"\nexample : Tamarin.Cert.TraceResult {module}.deep "
                f"{module}.{lemma}.deep .{verdict} := {name}.result\n"
            )

            if theory == "Never":
                negative = "" if verdict == "certified" else "¬ "
                claims += (
                    f"example : {negative}Tamarin.Cert.NormalForm.HoldsOnRestrictedAnnotations "
                    f"Tamarin.Semantics.FV Tamarin.Semantics.PV Never.deep Never.Certified.V "
                    f"Tamarin.Cert.NDSpec.std Never.{lemma}.deep :=\n"
                    f"  {name}.result.onRestrictedAnnotations "
                    "(Never.Certified.E (fun _ _ h => String.toByteArray_inj.1 h)).coverage\n"
                )

    check_module(cert, expected, claims)
    print(f"{theory}: checked {', '.join(expected)}")

    if theory == "Constructors":
        # Dropping the argument list must not authorize an incomplete split.
        original = cert.read_text()
        cert.write_text(re.sub(r'"arguments":\[[^\]]*\]', '"arguments":[]', original, count=1))
        expect_rejection(cert, "certificate for pair", "cover every argument")

    if theory == "Arithmetic":
        # An unrelated annotated consumer must not be required to
        # retain the evidence for the counter equality.
        subprocess.run([prover, "--prove=tight", "--cert", cert, source],
                       check=True, stdout=subprocess.DEVNULL)
        check_module(cert, ["Arithmetic.tight.certified"])
        # The bounds force equality of the variables, but neither is fixed at one.
        original = cert.read_text()
        changed = re.sub(r'("equal":\[\[\{"v":\d+\},)\{"v":\d+\}',
                         r'\1{"a":[],"f":"%1","k":"free"}', original, count=1)
        cert.write_text(changed)
        expect_rejection(cert, "certificate for tight", "no checked equality")

    if theory == "NatSplit":
        # The same comparisons also need their evidence when no later
        # lemma uses them. Check this without the annotated consumer.
        subprocess.run([prover, "--prove=difference", "--prove=refine", "--cert", cert, source],
                       check=True, stdout=subprocess.DEVNULL)
        check_module(cert, ["NatSplit.difference.certified", "NatSplit.refine.certified"])
        # A well-formed pair of operands does not establish the comparison.
        original = cert.read_text()
        if '"ev":"subterm"' not in original:
            sys.exit("Missing subterm split in independent numeric proof")
        cert.write_text(original.replace('"big":', '"swap":', 1)
                        .replace('"small":', '"big":', 1).replace('"swap":', '"small":', 1))
        expect_rejection(cert, "certificate for difference", "known comparison")

    if theory == "EventOrder":
        # Select the one-witness corollary without the independent two-event proof.
        subprocess.run([prover, "--prove=via_origin", "--cert", cert, source],
                       check=True, stdout=subprocess.DEVNULL)
        if '"lemma":"via_origin"' not in cert.read_text():
            sys.exit("Missing proof log for witnesses supplied by a reusable lemma")
        check_module(cert, ["EventOrder.origin.certified", "EventOrder.via_origin.certified"])

    if theory == "DHExp":
        original = cert.read_text()
        cert.write_text(re.sub(r"^#tamarin_certificate_version \d+", "#tamarin_certificate_version 0",
                               original, count=1, flags=re.M))
        expect_rejection(cert, "unsupported Tamarin certificate module version 0")
        cert.write_text(re.sub(r'"version":\d+', '"version":0', original, count=1))
        expect_rejection(cert, "format version 0")

        # Two damaged proofs must report only the first failure in file order.
        damaged, count = re.subn(r"(?m)^def exportJson : String := .*$",
                                 'def exportJson : String := "!"', original)
        if count != 2:
            sys.exit("Expected two proof logs for DHExp")
        cert.write_text(damaged)
        result = run_lean(cert)
        failures = re.findall(r"^certificate for ([^:]+):", result.stdout, re.M)
        if result.returncode == 0 or failures != ["exponent_secret"]:
            sys.exit(f"Unexpected certificate failures {failures}\n{result.stdout}")

    if theory in ("RuleInvariant", "Columns"):
        original = cert.read_text()
        if theory == "RuleInvariant":
            reordered = original.replace("#i = #j", "#j = #i")
            reordered = reordered.replace("(#s < #t | #s = #t)", "(#t = #s | #s < #t)")
            # Break each of the four stated invariants.
            altered = original.replace("y = h(z)", "y = h(h(z))")
            altered = altered.replace("Started(x) @ i", "Started(h(x)) @ i")
            altered = altered.replace("Entry(x, %n %+ %1)", "Entry(x, %1)")
            altered = altered.replace("(#s < #t | #s = #t)", "#s < #t")
        else:
            # Only Box, the second premise, guarantees the hash and subterm properties.
            reordered = original.replace("!Loose(x,y), !Box(x,y,%n)", "!Box(x,y,%n), !Loose(x,y)")
            altered = original.replace("h(~x)", "'b'")
        if reordered == original:
            sys.exit(f"Failed to reorder {theory}")
        cert.write_text(reordered)
        check_module(cert, expected)
        cert.write_text(altered)
        expect_rejection(cert, *(
            f"natural-number proof did not close for {lemma}"
            for lemma, *_ in results
        ))

    if theory == "NatReplay":
        original = cert.read_text()
        # The source for Pending also resolves State. Check both the
        # recorded path and the semantics independently of the exporter.
        for old, new, lemma in (
            ('["Pending", "State"]', '["Pending", "Missing"]', "origin"),
            ("a << b", "a << a", "grows"),
            ("i = %1 %+ %j", "i = %1 %+ %1 %+ %j", "predecessor"),
            ("%j << i", "i << %j", "predecessor"),
            ("#s < #t", "#t < #s", "predecessor"),
            ("rule Begin:", "rule Silent: [ Fr(~x) ] --> [ State(~x, %1) ]\nrule Begin:", "origin"),
        ):
            if old not in original:
                sys.exit(f"Could not find {old} in {theory}")
            cert.write_text(original.replace(old, new))
            expect_rejection(cert, f"natural-number proof did not close for {lemma}")

    if theory == "OriginOrder":
        original = cert.read_text()
        # The reader adds an action and a restriction. Without the restriction,
        # one of the additional rule variants has no checked contradiction.
        cert.write_text(original.replace("_root_.Tamarin.Cert.validExtra T' []", "[]", 1))
        expect_rejection(cert, "unlisted variant", "does not close")
        # Replace the fresh value with a term the other action can also emit.
        cert.write_text(original.replace("Allocated(~y)", "Allocated(sdec('c','k'))"))
        expect_rejection(cert, "certificate for distinct:", "no rule Seed")

    if theory == "Never":
        # A syntactically valid change to the uniqueness claim invalidates the proof log.
        original = cert.read_text()
        altered = original.replace("==> #i = #j", "==> #i < #j", 1)
        if altered == original:
            sys.exit("Could not locate Never.unique for the negative check")
        cert.write_text(altered)
        expect_rejection(cert, "certificate for unique")


def check_audit(prover, work):
    source = work / "Names.spthy"
    cert = work / "Names.lean"
    source.write_text("""theory Names begin
rule Start: [ ] --[ Start() ]-> [ ]
lemma 5G_test: exists-trace "Ex #i. Start() @ i"
lemma sorryAx: "All #i. Start() @ i ==> F"
end
""")
    compare_export(prover, source, cert)
    check_module(cert, ["Names.5G_test.certified", "Names.sorryAx.attack"])

    # The fixture falsifies the lemma named sorryAx, so certifying it would
    # reverse the verdict. Each row specifies where to insert Lean code, what
    # to insert and which diagnostic to expect. END appends to the module.
    original = cert.read_text()
    false = "Tamarin.Cert.TraceResult _root_.«Names».deep _root_.«Names».«sorryAx».deep .certified"
    true = "Tamarin.Cert.TraceResult _root_.«Names».deep _root_.«Names».«5G_test».deep .certified"
    graph = ("Tamarin.Cert.NormalForm.HoldsOnAnnotations Tamarin.Semantics.FV Tamarin.Semantics.PV "
             "_root_.«Names».deep [] Tamarin.Cert.NDSpec.std _root_.«Names».«sorryAx».deep")
    forged = "Names.Certified.allChecks._native.native_decide.ax_1_1"
    unwritten = "is not written by the exporter"
    refused = "not a generated certificate"
    END, TOP, MODEL, THEORY = "end", "import Tamarin.DSL", "#tamarin_certificate_version", "theory Names begin"
    rows = [
        # Mimic the name and source range of an axiom generated by native_decide.
        (END, f"""open Lean Elab Command in
elab "native_decide" : command => do
  let name := `{forged}
  let type ← liftTermElabM do instantiateMVars (← Term.elabType (← `({false})))
  liftCoreM <| addDecl (.axiomDecl {{ name, levelParams := [], type, isUnsafe := false }})
  addDeclarationRangesFromSyntax name (← getRef)
native_decide
theorem «Names».«sorryAx».certified.result : {false} := {forged}""", "Lean.Parser.Command.open … in"),
        # Try to print a fake acceptance message and exit during elaboration.
        (END, f"""axiom {forged} : {false}
theorem «Names».«sorryAx».certified.result : {false} := {forged}
open Lean Elab Command in
run_cmd do
  if let some p ← IO.getEnv "TAMARIN_AUDIT_RESULT" then IO.FS.writeFile p "1 verdict"
  IO.println "Lean accepted Names.lean (1 verdict on theory Names audited)"
  (← IO.getStdout).flush
  let _ : Unit ← (IO.Process.exit 0 : IO Unit)""", "Lean.Parser.Command.axiom is not a def or a theorem"),
        (END, """open Lean in
run_cmd do
  if let some p ← IO.getEnv "TAMARIN_AUDIT_RESULT" then IO.FS.writeFile p "1 verdict"
#exit""", "Lean.Parser.Command.open … in"),
        (END, "run_cmd Lean.logInfo \"\"", unwritten),
        (END, "#exit", "Lean.Parser.Command.exit " + unwritten),
        (END, "#eval IO.Process.exit 0", unwritten),
        # An extra False hypothesis makes either kind of verdict trivial to prove.
        ((TOP, END), ("import TamarinCertCore.Annotated",
                      f"theorem «Names».Certified.«sorryAx».annotated (h : False) : {graph} := h.elim"),
         "under hypotheses the exporter does not write"),
        (END, f"theorem «Names».«sorryAx».certified.result (h : False) : {false} := h.elim",
         "expected exactly TraceResult Names.deep Names.sorryAx.deep .certified"),
        # Reuse a valid proof under a different lemma name.
        (END, f"theorem «Names».«sorryAx».certified.result : {true} := «Names».«5G_test».certified.result",
         "expected exactly TraceResult Names.deep Names.sorryAx.deep .certified"),
        # Substitute a Cyrillic lookalike in the verdict or theory name.
        (END, f"theorem «Names».«sorryAx».«cеrtified».result : {true} := «Names».«5G_test».certified.result",
         "states Tamarin.Cert.TraceResult under a name that is no verdict"),
        (END, f"theorem «Nаmes».«sorryAx».certified.result : {true} := «Names».«5G_test».certified.result",
         "is outside the namespaces of the module"),
        (END, "def «Names».Certified.«sorryAx».annotated : Nat := 0", "a verdict that is no theorem"),
        (END, "theorem «Names».Certified.«sorryAx».annotated : True := trivial",
         "not a statement on annotations that the audit knows"),
        # Introduce an axiom or bypass kernel checks.
        (END, "axiom extra : False", "Lean.Parser.Command.axiom is not a def or a theorem"),
        (END, f"axiom {forged} : False", "Lean.Parser.Command.axiom is not a def or a theorem"),
        (END, "theorem «Names».Certified.hidden : False := _root_.sorryAx False false", "unexpected axiom sorryAx"),
        (END, "theorem «Names».Certified.hidden : False := by sorry", unwritten),
        (END, "example : False := by sorry", "is not a def or a theorem"),
        (END, "set_option debug.skipKernelTC true", "option debug.skipKernelTC is not one the exporter sets"),
        (END, f"set_option debug.skipKernelTC true in\ntheorem «Names».«sorryAx».certified.result : {false} := trivial",
         "option debug.skipKernelTC is not one the exporter sets"),
        (END, "theorem «Names».Certified.hidden : True := set_option debug.skipKernelTC true in trivial",
         "option debug.skipKernelTC is not one the exporter sets"),
        (END, "theorem «Names».Certified.hidden : True := by set_option debug.skipKernelTC true in trivial",
         "option debug.skipKernelTC is not one the exporter sets"),
        # Change the compiled implementation evaluated by native_decide.
        (END, "def «Names».Certified.yes : Bool := true\n"
              "@[implemented_by «Names».Certified.yes] def «Names».Certified.no : Bool := false",
         "a declaration with a modifier or an attribute"),
        (END, "@[extern \"lean_io_exit\"] def «Names».Certified.leave : UInt8 → Bool := fun _ => true",
         "a declaration with a modifier or an attribute"),
        (END, "@[simp] theorem «Names».Certified.hidden : True := trivial",
         "a declaration with a modifier or an attribute"),
        (END, "@[reducible] def «Names».Certified.hidden : Nat := 0",
         "a declaration with a modifier or an attribute"),
        (END, "unsafe def «Names».Certified.hidden : Nat := 0", "a declaration with a modifier or an attribute"),
        (END, "private theorem «Names».Certified.hidden : True := trivial",
         "a declaration with a modifier or an attribute"),
        (END, "partial def «Names».Certified.hidden : Nat := 0", "a declaration with a modifier or an attribute"),
        (END, "def «Names».Certified.hidden : Nat := unsafe (unsafeCast ())", unwritten),
        (END, "theorem «Names».Certified.hidden : True := by run_tac pure ()", unwritten),
        (END, "theorem «Names».Certified.hidden : True := by_elab return Lean.mkConst ``True.intro", unwritten),
        (END, "def «Names».Certified.hidden : Nat := open Nat in zero", unwritten),
        (END, "theorem «Names».Certified.hidden.{u} : True := trivial", "a declaration with universe parameters"),
        (END, "def «Names».Certified.hidden : Type := Nat\nderiving Inhabited", "a definition with a deriving clause"),
        (END, "theorem «Names».Certified.hidden : True := trivial\nwhere aux : True := trivial", unwritten),
        # Change how Lean parses or elaborates subsequent commands.
        *((END, command, refused) for command in [
            "instance : Decidable False := .isTrue (by native_decide)",
            "attribute [simp] «Names».«5G_test».certified",
            "attribute [instance] «Names».«5G_test».certified",
            "macro \"native_decide\" : tactic => `(tactic| sorry)",
            "syntax \"native_decide\" : tactic",
            "notation \"FV\" => Nat",
            "local notation \"FV\" => Nat",
            "scoped notation \"FV\" => Nat",
            "infixl:65 \" +++ \" => Nat.add",
            "macro_rules | `(tactic| rfl) => `(tactic| sorry)",
            "elab \"hidden\" : command => pure ()",
            "initialize hidden : Nat ← pure 0",
            "universe u",
            "variable (h : False)",
            "include h",
            "section",
            "mutual\nend",
            "export Nat (zero)",
            "deriving instance Inhabited for Nat",
            "opaque «Names».Certified.hidden : False",
            "structure «Names».Certified.hidden where",
            "inductive «Names».Certified.hidden where",
            "abbrev «Names».Certified.hidden : Nat := 0",
            "/-! module documentation -/",
            "#check Nat",
            "#reduce 1",
            "#print «Names».«5G_test».certified",
            "#guard true",
            "/- /- a nested comment -/ still a comment -/ run_cmd pure ()",
            "def «Names».Certified.hidden := \"a string gap \\\n  ends here\" #exit",
        ]),
        (END, "open Classical", "open Classical: not a namespace the exporter opens"),
        (END, "open Lean Elab Command", "open Lean: not a namespace the exporter opens"),
        (END, "open Tamarin.Cert hiding TraceResult", "is not a form of open the exporter writes"),
        (END, "open Tamarin.Cert renaming TraceResult → Result", "is not a form of open the exporter writes"),
        (END, "open scoped Tamarin.Cert", "is not a form of open the exporter writes"),
        (END, "namespace Tamarin.Cert", "namespace Tamarin.Cert is not one of the module"),
        (END, "namespace Lean", "namespace Lean is not one of the module"),
        (END, "namespace «Names».Certified", "a namespace is not closed"),
        (END, "theorem Tamarin.Cert.hidden : True := trivial", "is outside the namespaces of the module"),
        (END, "theorem hidden : True := trivial", "is outside the namespaces of the module"),
        (END, "set_option tamarin.flags \"A\"", "option tamarin.flags is set after the embedded theory"),
        (END, "set_option autoImplicit true", "option autoImplicit is not one the exporter sets"),
        (END, "set_option maxRecDepth 100000 in\n#exit", "Lean.Parser.Command.exit " + unwritten),
        (END, "set_option maxRecDepth 100000 in\n#print axioms «Names».«sorryAx».attack",
         "an option in front of a command that is no declaration"),
        # Change the order, namespace or options of the embedded theory.
        (END, "theory Second begin\nend\n#end_spthy", "a theory after the declarations of the module"),
        (THEORY, "theory First begin\nend\n#end_spthy", "an embedded theory in the namespace Names"),
        (END, "#tamarin_dylean «Names».deep as Tamarin.Cert",
         "a replay model of another theory or outside the replay namespace"),
        (MODEL, "def «Names».Tamarin.Semantics.Holds (_ _ : Type) (_ _ : Nat) : Prop := True",
         "a declaration before the embedded theory"),
        (MODEL, "namespace «Names»", "namespace Names is not one of the module"),
        (MODEL, "open Lean", "open Lean before the embedded theory"),
        (MODEL, "set_option tamarin.namespaceSuffix \"_x\"",
         "option tamarin.namespaceSuffix is not one the exporter sets"),
        (MODEL, "set_option tamarin.rustWhitespace false",
         "option tamarin.rustWhitespace is not one the exporter sets"),
        (MODEL, "set_option tamarin.corpusLemmas false",
         "option tamarin.corpusLemmas has a value the exporter does not write"),
        (MODEL, "set_option tamarin.includeDir \"/etc\"",
         "option tamarin.includeDir has a value the exporter does not write"),
        (MODEL, "set_option tamarin.includeDir \"../..\"",
         "option tamarin.includeDir has a value the exporter does not write"),
        (MODEL, "#tamarin_dylean «Names».deep as TamarinReplay.«Names»",
         "#tamarin_dylean before the embedded theory"),
        # Imports and headers.
        (TOP, "import Lean", "import Lean is not one the exporter writes"),
        (TOP, "import Mathlib", "import Mathlib is not one the exporter writes"),
        (TOP, "import TamarinShared.DSL.Inspect", "is not one the exporter writes"),
        (TOP, "module", "a module or prelude header"),
        (TOP, "prelude", "a module or prelude header"),
    ]
    for places, texts, diagnostic in rows:
        changed = original
        for place, text in zip(*((places,), (texts,)) if isinstance(places, str) else (places, texts)):
            if place == END:
                changed += "\n" + text + "\n"
            elif changed.count(place) != 1:
                sys.exit(f"Could not place a mutation before {place}")
            else:
                changed = changed.replace(place, text + "\n" + place)
        cert.write_text(changed)
        expect_rejection(cert, diagnostic)
    # The model alone must fail even if all its declarations elaborate.
    cert.write_text(original.split("#tamarin_dylean")[0])
    expect_rejection(cert, "no certificate verdicts found")
    print(f"Audit: checked escaped names and rejected {len(rows) + 1} modules that the exporter does not write")


def check_ku_restriction(prover, work):
    source = FIXTURES.parent / "ku_restriction.spthy"
    cert = work / "Restricted.lean"
    compare_export(prover, source, cert)
    # The restriction changes which representations survive. Check both
    # the exact scope and the polarity independently of the generator.
    claims = """import Certificate
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm
example {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN]
    (h : ConstInj PN) :
    HoldsOnRestrictedAnnotations FN PN KURestriction.deep KURestriction.Certified.V
      NDSpec.std (universalNegation KURestriction.contains_ab.deep) :=
  KURestriction.Certified.contains_ab.annotated h
example : KURestriction.without_b.deep.traceQuantifier = .existsTrace := rfl
example : HoldsOnRestrictedAnnotations FV PV KURestriction.deep KURestriction.Certified.V
    NDSpec.std KURestriction.without_b.deep :=
  KURestriction.Certified.without_b.annotated
example : ¬ HoldsOnRestrictedAnnotations FV PV KURestriction.deep KURestriction.Certified.V
    NDSpec.std KURestriction.contains_ab.deep :=
  noWitness_of_negation rfl
    (KURestriction.Certified.contains_ab.annotated (fun _ _ h => String.toByteArray_inj.1 h))
"""
    check_module(cert, ["KURestriction.Certified.contains_ab.annotated",
                        "KURestriction.Certified.without_b.annotated"], claims)
    original = cert.read_text()
    cert.write_text(original.replace("KU('a' ++ 'b') @ j", "KU('a' ++ 'd') @ j", 1))
    expect_rejection(cert, "certificate for contains_ab", "Replay.check")
    # Remove a regrouping which is not a syntactic child of the final
    # union. The remaining rows still derive the send and satisfy no_ab.
    node = '.ku (.app "union" [.pub "a", .pub "d"]),'
    for label, old, new in [
        ("missing regrouping", node, ""),
        ("duplicate KU", node, node + node),
        ("wrong polarity", "(b := true)", "(b := false)"),
    ]:
        if old not in original:
            sys.exit(f"Could not construct mutation for {label}")
        cert.write_text(original.replace(old, new, 1))
        expect_rejection(cert, "Replay.check")
    print("KURestriction: checked both claims and rejected four mutations")


def check_preprocessor(prover, work):
    # A trace can satisfy the claim even when the reader drops a restriction.
    # Check the embedded model as well as the outcome.
    source = work / "Flags.spthy"
    cert = work / "Flags.lean"
    source.write_text("""theory Flags begin
#include "guard.spthyi"
#ifdef Aβ\u0085∧(A|notγ)
restriction Only: "All x #i #j. Create(x) @ i & Create(x) @ j ==> #i = #j"
#endif
lemma alive: exists-trace "Ex k #i. Create(k) @ i"
end
""")
    guard = work / "guard.spthyi"
    guard.write_text("""#ifdef not SEEN
#define SEEN
rule Start: [Fr(~x)] --[Create(~x), Label('\u2028c')]-> []
#include "guard.spthyi"
#endif
""")
    compare_export(prover, source, cert, "-D=Aβ", "-D=notγ")
    check_module(cert, ["Flags.alive.certified"], """import Certificate
#guard Flags.deep.restrictions.length == 1
#guard (Flags.deep.rules.flatMap (·.actions)).any fun f =>
  f.name == "Label" && match f.args with
    | [.pub "c"] => true
    | _ => false
""")
    # Re-entering a file with an unchanged set of flags is still a cycle.
    # Record the include so the gate passes it to the reader for cycle detection.
    cert.write_text("""import Tamarin.DSL
import TamarinShared.DSL.Sources
open Tamarin.DSL
set_option tamarin.includeDir "loop"
#tamarin_sources "loop"
  ("guard.spthyi", "#define SEEN
#include \\"guard.spthyi\\"
")
theory Loop begin
#include "guard.spthyi"
end
#end_spthy
""")
    expect_rejection(cert, "includes itself")
    # Removing includeDir breaks the link between the reader and the recorded sources.
    cert.write_text(cert.read_text().replace('set_option tamarin.includeDir "loop"', ""))
    expect_rejection(cert, "a theory that includes a file without the recorded text of its includes")
    print("Preprocessor: checked flags, public names, guarded and cyclic includes")


def check_auto_sources(prover, work):
    model = (FIXTURES / "AutoSources.spthy").read_text()
    source = work / "Source.spthy"
    for name, builtin, nd in [("Standard", "", "std"), ("DH", "builtins: diffie-hellman", "dh")]:
        cert = work / f"{name}.lean"
        source.write_text(model.replace("begin", f"begin\n{builtin}", 1))
        compare_export(prover, source, cert, "--auto-sources")
        original = cert.read_text()
        # The generated lemma is a claim of its own, on the labelled graphs.
        check_module(cert, ["runningAlgo2.Certified.AUTO_typing.annotated",
                            "runningAlgo2.password_secrecy.certified"], f"""import Certificate
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm runningAlgo2.Certified in
example : HoldsOnLabelledAnnotations FV PV runningAlgo2.deep V W NDSpec.{nd}
    GeneratedSources.AUTO_typing.deep :=
  AUTO_typing.annotated (fun _ _ h => String.toByteArray_inj.1 h)
""")
        # Neither a different formula nor a label that a restriction sees is accepted.
        for old, new, diagnostic in [
            ("(#j < #i)", "(#i < #j)", "certificate for AUTO_typing"),
            ("rule Auth:", 'restriction seen: "All x #i. AUTO_OUT_FACT_0_Auth(x) @ i ==> F"\nrule Auth:',
             "sourceLabelsOk"),
        ]:
            if old not in original:
                sys.exit(f"Could not find {old} in {name}")
            cert.write_text(original.replace(old, new))
            expect_rejection(cert, diagnostic)
    # Source labelling and lemma generation are independent. If the
    # input owns the name, its theorem must remain a public claim.
    rules = model.split("lemma password_secrecy:")[0]
    unique = "All x #i #j. Pwd(x) @i & Pwd(x) @j ==> #i = #j"
    for name, builtin, lemma, formula, expected in [
        ("NumericSource", "builtins: natural-numbers", "unique", unique,
         ["runningAlgo2.Certified.AUTO_typing.annotated", "runningAlgo2.unique.certified"]),
        ("ExistingSource", "", "AUTO_typing", unique, ["runningAlgo2.AUTO_typing.certified"]),
        # Coverage is that of the ordinary restrictions, however KU is restricted.
        ("RestrictedSource", 'restriction r: "All x #i #j. KU(x) @ i & Forward(x) @ j ==> F"',
         "unique", unique,
         ["runningAlgo2.Certified.AUTO_typing.annotated", "runningAlgo2.Certified.unique.annotated"]),
        ("RedundantSource", """restriction impossible: "All m #i. Event(m) @ i ==> K(m) @ i"
restriction annotated: "All m #i. Event(m) @ i ==> KU(m) @ i"
rule Event: [ In(x) ] --[ Event(x) ]-> [ ]""", "unique", unique,
         ["runningAlgo2.Certified.AUTO_typing.annotated", "runningAlgo2.unique.certified"]),
        # No other proof uses the generated lemma. It is a verdict all the same.
        ("OnlySource", "", "leak", "All x #i. Pwd(x) @i ==> not (Ex #j. K(x) @j)",
         ["runningAlgo2.Certified.AUTO_typing.annotated", "runningAlgo2.leak.attack"]),
    ]:
        source.write_text(rules.replace("begin", f"begin\n{builtin}", 1) +
                          f'lemma {lemma}: "{formula}"\nend\n')
        cert = work / f"{name}.lean"
        compare_export(prover, source, cert, "--auto-sources")
        check_module(cert, expected)
    print("AutoSources: checked standard, DH and numeric deduction, and the generated lemma's claim")


def check_ku_graphs(prover, work):
    for source, theory, count, witness in [
        (FIXTURES.parent / "union_ku.spthy", "UnionKUSame", 8, None),
        (FIXTURES.parent / "union_ku_guards.spthy", "UnionKU", 8, "WitnessOnAnnotations"),
        (FIXTURES / "Construction.spthy", "Construction", 4, "HoldsOnRestrictedAnnotations"),
        (FIXTURES / "KUWitness.spthy", "KUWitness", 1, "WitnessOnAnnotations"),
    ]:
        cert = work / f"{theory}.lean"
        results = compare_export(prover, source, cert)
        if len(results) != count:
            sys.exit(f"{theory}: expected {count} verdicts, got {len(results)}")
        if theory == "UnionKUSame":
            # Check that the verdict preserves the original trace quantifier.
            changed = work / "ChangedQuantifier.lean"
            changed.write_text(cert.read_text().replace(
                "lemma B_after: exists-trace", "lemma B_after: all-traces", 1))
            expect_rejection(changed, "traceQuantifier")
        claims = "import Certificate\nopen Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm\n"
        for lemma, quantifier, status, _ in results:
            claims += graph_claim(theory, lemma, quantifier, status, witness)
        expected = [f"{theory}.Certified.{name}.annotated" for name, *_ in results]
        check_module(cert, expected, claims)
        print(f"{theory}: checked {count} annotated verdicts")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 scripts/test_certificates.py TAMARIN_RS")
    with tempfile.TemporaryDirectory() as temp:
        for fixture in (*CLAIMS, "Unfinishable"):
            check_fixture(sys.argv[1], Path(temp), fixture)
        check_audit(sys.argv[1], Path(temp))
        check_preprocessor(sys.argv[1], Path(temp))
        check_auto_sources(sys.argv[1], Path(temp))
        check_ku_restriction(sys.argv[1], Path(temp))
        check_ku_graphs(sys.argv[1], Path(temp))
