//! The proof logs (`docs/certificate-lean-module.md` §4): checked graph
//! exclusions from the proof records. All claims use one shared build and
//! evaluation.
use super::{print_axioms, root, Block, Claim, Evidence, Family, Module, Plan, BASE};
use crate::certify::lean_string;
use crate::certify::ProofKind;
use std::collections::BTreeMap;
use std::io;
use std::path::Path;

/// The same dependencies supply the guarded assumptions and the proofs
/// of their validity. Resolve them once, before emitting either declaration.
pub(super) struct Graph<'a> {
    claim: &'a Claim,
    index: usize,
    kind: &'a ProofKind,
    induction: bool,
    sub: String,
    terms: String,
    chain: String,
    check: String,
    diagnostic: String,
}

impl Plan {
    fn renamer(&self) -> String {
        let pairs = self
            .renames
            .iter()
            .map(|(k, v)| format!("({}, {})", lean_string(k), lean_string(v)))
            .collect::<Vec<_>>();
        format!("(CertReport.renamer [{}])", pairs.join(", "))
    }

    /// Inside the `Certified` block, after the evidence.
    pub(super) fn theory(&self, m: &mut Module, path: &Path) -> io::Result<()> {
        m.export("theoryExport", path)?;
        if self.labelled {
            let renamer = self.renamer();
            m.emit(&format!(
                r#"def W : List Tamarin.Semantics.Rule :=
  (sourceVariants T V theoryExport {renamer}).toOption.getD V
def T' : Tamarin.Semantics.Theory := T.withRules W"#
            ))?;
        }
        Ok(())
    }

    /// The unifier as an argument: an application needs parentheses.
    fn unifier_term(&self) -> String {
        let unifier = self.unifier();
        if self.family == Family::Fragment {
            unifier.into()
        } else {
            format!("({unifier})")
        }
    }

    fn check(&self, sub: &str, induction: bool) -> String {
        let u = self.unifier_term();
        let t = root(&format!("{}.T'", self.names().certified()));
        let b = format!("{sub}.built");
        let x = format!("{sub}.extra");
        let nd = self.nd();
        if induction {
            format!("_root_.Tamarin.Cert.checkSI {u} {t} _root_.Tamarin.Cert.Builder.formulaFuel {x} {b}.2.1 {b}.2.2.1 {sub}.g {x} {b}.2.2.2{nd}")
        } else {
            format!("_root_.Tamarin.Cert.checkS {u} {t} {x} {b}.2.1 {b}.2.2 (.ofGFs ({sub}.g :: {x})){nd}")
        }
    }

    pub(super) fn proofs<'a>(
        &self,
        m: &mut Module,
        claims: &[&'a Claim],
    ) -> io::Result<BTreeMap<&'a str, Graph<'a>>> {
        let mut graphs: BTreeMap<&str, Graph> = BTreeMap::new();
        if claims.is_empty() {
            return Ok(graphs);
        }
        let names = self.names();
        let certified = names.certified();
        let mut items = Vec::new();

        // Only ordinary proofs with exactly the same ordered dependencies
        // can use a table together. Its final prefix is in the last build.
        let mut groups = BTreeMap::new();
        for (k, c) in claims.iter().enumerate() {
            if let Evidence::Proof {
                deps,
                induction: false,
                ..
            } = &c.via
            {
                groups
                    .entry(deps)
                    .and_modify(|last| *last = Some(k))
                    .or_insert(None);
            }
        }
        let share = if groups.values().any(Option::is_some) {
            " (shared := true)"
        } else {
            ""
        };
        let mut prepared = String::new();
        for (k, c) in claims.iter().enumerate() {
            let Evidence::Proof {
                path,
                deps,
                induction,
                kind,
                ..
            } = &c.via
            else {
                unreachable!()
            };
            let name = &c.name;
            let sub = names.certified_lemma(&c.ident);
            let mut target = c.target(names);
            if *kind == ProofKind::NoTrace {
                target = format!("_root_.Tamarin.Cert.universalNegation {target}");
            }
            let mut terms = Vec::new();
            let mut chain = String::new();
            // The plan places every dependency's proof log before this one.
            for d in deps {
                let dep = &graphs[d.as_str()];
                terms.push(dep.claim.target(names));
                chain.push_str(&format!("List.forall_mem_cons.2 ⟨{}.no hci, ", dep.sub));
            }
            chain.push_str("fun _ h => nomatch h");
            chain.push_str(&"⟩".repeat(deps.len()));
            let terms = terms.join(", ");
            let block = Block::new(&sub)
                .open("Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder")
                .open(&certified);
            m.block(block, |m| {
                m.emit(&format!(
                    r#"def L : Tamarin.Semantics.Lemma := {target}
def g : GF := (_root_.Tamarin.Cert.convert _root_.Tamarin.Cert.Builder.formulaFuel true L.formula).getD _root_.Tamarin.Cert.gfalse
theorem conv : _root_.Tamarin.Cert.convert _root_.Tamarin.Cert.Builder.formulaFuel true L.formula = .some g := rfl"#
                ))?;
                m.emit(&format!(
                    "def extra : List GF := _root_.Tamarin.Cert.validExtra T' [{terms}]"
                ))?;
                m.export("exportJson", path)
            })?;
            items.push(format!("({sub}.L, {sub}.exportJson, {sub}.extra)"));
            let mut diagnostic = format!("builtAll.getD {k} (.error \"missing result\")");
            let check = if let (false, Some(Some(last))) = (*induction, groups.get(deps)) {
                if k == *last {
                    let u = self.unifier_term();
                    let nd = self.nd();
                    let t = root(&format!("{certified}.T'"));
                    prepared.push_str(&format!("def prepared{k} := _root_.Tamarin.Cert.Builder.prepareChecks {u} {t} {sub}.extra {sub}.built.2.1{nd}\n"));
                } else {
                    let owner = &claims[*last].name;
                    diagnostic = format!(
                        "_root_.CertReport.withSharedSources ({diagnostic}) {} (builtAll.getD {last} (.error \"missing result\"))",
                        lean_string(owner)
                    );
                }
                let table = root(&format!("{certified}.prepared{last}"));
                format!("{table}.run {sub}.built.2.2 (.ofGFs ({sub}.g :: {sub}.extra))")
            } else {
                self.check(&sub, *induction)
            };
            graphs.insert(
                name.as_str(),
                Graph {
                    claim: c,
                    index: k,
                    kind,
                    induction: *induction,
                    sub,
                    terms,
                    chain,
                    check,
                    diagnostic,
                },
            );
        }
        let items = items.join(",\n    ");
        let renamer = self.renamer();
        // One block builds every proof log and checks the whole batch.
        let block = Block::new(&certified)
            .open("Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra");
        m.block(block, |m| {
            m.emit(&format!(
                r#"/-- Share sources only between lemmas with the same assumptions. -/
def builtAll : List (Except String Built) :=
  buildFile T' theoryExport [
    {items}]
    {renamer}{share}"#
            ))?;
            for (k, c) in claims.iter().enumerate() {
                let (ty, ctor, method) = if graphs[c.name.as_str()].induction {
                    (
                        "LCert × Tamarin.Semantics.TimepointVar",
                        "certOfI",
                        "induction",
                    )
                } else {
                    ("Cert", "certOf", "notInduction")
                };
                m.emit(&format!(
                    r#"def {ident}.built : GF × List SrcCert × {ty} :=
  {ctor} ((builtAll.getD {k} (.error "")) >>= Built.{method})"#,
                    ident = c.ident
                ))?;
            }
            if !prepared.is_empty() {
                m.emit(&prepared)?;
            }
            // Give each tail a name, so extracting the kth check needs only one
            // projection. The generated declarations grow linearly in the batch.
            let mut code = String::new();
            let mut next = String::from("true");
            for (k, c) in claims.iter().enumerate().rev() {
                let graph = &graphs[c.name.as_str()];
                let label = lean_string(&c.name);
                let (term, diagnostic) = (&graph.check, &graph.diagnostic);
                code.push_str(&format!("def batch{k} : Bool := _root_.CertReport.reportCheck {label} (fun _ => {diagnostic}) ({term}) && {next}\n"));
                next = format!("batch{k}");
            }
            m.emit(&code)?;
            let mut code = String::from("theorem checks0 : batch0 = true := by native_decide\n");
            for k in 1..claims.len() {
                code.push_str(&format!(
                    "theorem checks{k} : batch{k} = true := (Bool.and_eq_true_iff.1 checks{}).2\n",
                    k - 1
                ));
            }
            m.emit(&code)
        })?;
        Ok(graphs)
    }

    pub(super) fn graph(&self, m: &mut Module, g: &Graph<'_>) -> io::Result<()> {
        let Graph {
            claim: c,
            sub,
            index: k,
            terms,
            chain,
            check,
            ..
        } = g;
        let induction = g.induction;
        let binders = self.binders();
        let (valid_binders, arg) = if terms.is_empty() {
            (BASE, "_hci")
        } else {
            (binders.as_str(), "hci")
        };
        let nd = self.nd();
        let suffix = if induction { "I" } else { "" };
        let checker = if self.labelled {
            let closed = if induction {
                " (NDSpec.std_dropLastClosed _)"
            } else {
                ""
            };
            format!("noCounterexampleMod_of_certS{suffix} (T := T') (E hci).eqFacts (E hci).sound{closed}")
        } else {
            format!("(E hci).no_of_checkS{suffix}")
        };
        let names = self.names();
        let certified = names.certified();
        let block = Block::new(sub)
            .open("Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra Tamarin.Cert.NormalForm")
            .open(&certified);
        let source = self.labelled && c.generated;
        m.block(block, |m| {
            m.emit(&format!(
                r#"theorem check : {check} = true :=
  _root_.CertReport.of_reportCheck (Bool.and_eq_true_iff.1 _root_.{certified}.checks{k}).1"#
            ))?;
            m.emit(&format!(
                r#"theorem valid {valid_binders} ({arg} : ConstInj PN) : ∀ e ∈ extra, ValidMod FN PN T' e{nd} :=
  validExtra_validMod (Ls := [{terms}]) ({chain})"#
            ))?;
            m.emit(&format!(
                r#"theorem no {binders} (hci : ConstInj PN) :
    NoCounterexampleMod FN PN T' (.not L.formula){nd} :=
  {checker} conv (valid hci) (valid hci) _ _ check"#
            ))?;
            if source {
                return Ok(());
            }
            let mut original = "no";
            if self.labelled {
                m.emit(&format!(
                    r#"theorem original {binders} (hci : ConstInj PN) :
    NoCounterexampleMod FN PN (T.withRules V) (.not L.formula) :=
  noCounterexample_of_autoSources (T := T) (W := W) (by native_decide) (no hci)"#
                ))?;
                original = "original";
            }
            if *g.kind == ProofKind::Graph {
                // `annotated` depends on `no`: its axioms cover both.
                let nd = self.deduction();
                m.emit(&format!(
                    r#"theorem annotated {binders} (hci : ConstInj PN) :
    HoldsOnAnnotations FN PN T V {nd} L :=
  (E hci).annotated (L := L) rfl ({original} hci)"#
                ))
            } else {
                m.emit(
                    r#"theorem quant : L.traceQuantifier = .allTraces := rfl
set_option maxRecDepth 100000 in
theorem noKU_L : noKU L.formula = true := by decide +kernel"#,
                )?;
                m.emit(&format!(
                    r#"theorem holds {binders} (hci : ConstInj PN) : Tamarin.Semantics.Holds FN PN T L :=
  (E hci).holds quant noKU_L ({original} hci)"#
                ))
            }
        })?;
        if source || *g.kind == ProofKind::Graph {
            return m.emit(&print_axioms(&c.public_decl(names)));
        }
        let target = c.target(names);
        let mut proof = format!("{sub}.holds (fun _ _ h => String.toByteArray_inj.1 h)");
        if *g.kind == ProofKind::NoTrace {
            proof = format!("Tamarin.Cert.noTrace_of_negation (L := {target}) rfl ({proof})");
        }
        self.theorem(m, c, &target, &proof)
    }
}
