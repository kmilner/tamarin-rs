//! The per-theory evidence block (`docs/certificate-lean-module.md` §3):
//! one proof of the theory-wide algebra and normal-form hypotheses. The
//! caller opens the `Certified` namespace with `set_option maxRecDepth 100000`.
use super::{Family, Module, Plan, BASE};
use std::io;

impl Plan {
    pub(super) fn evidence(&self, m: &mut Module) -> io::Result<()> {
        let family = self.family;
        let dh = family == Family::Dh;
        let frag = family == Family::Fragment;
        // Lean checks each budget and variant family against this theory.
        let budget = 100;
        // Variant search traverses all terms of a rule. Large rules can
        // exhaust the search even when their variant families are small.
        let fuel = 500;
        m.emit(&format!(
            "def T : Tamarin.Semantics.Theory := {}",
            self.names().deep()
        ))?;
        if self.redundant_ku {
            m.emit(
                r#"-- Only the normal representation uses S. Each claim retains the original restrictions.
def S : Tamarin.Semantics.Theory := T.bookRestrictions
theorem redundant : T.redundantKU = true := by decide +kernel"#,
            )?;
        }
        let theory = if self.redundant_ku { "S" } else { "T" };
        if dh {
            m.emit(&format!(
                r#"open scoped Tamarin.Cert.Algebra.DHBuiltins in
set_option maxHeartbeats 0 in
theorem chk : sigChecks T.sig {budget} = true := by certify_dh_signature"#
            ))?;
        }
        if !frag {
            let success = format!("(checkVariants T {budget} {fuel} fams).isSome = true");
            let proof = if self.native_variants {
                "  native_decide"
            } else if dh {
                "  unfold V\n  rw [← checkVariantsK_eq]\n  simp only [checkVariantsK, chk, ite_true]\n  decide +kernel"
            } else {
                "  rw [← checkVariantsK_eq]\n  decide +kernel"
            };
            let checks = if dh {
                let factors = if self.bilinear {
                    "DH.factorRestricted V T.sig.bp"
                } else {
                    "DH.factorRestricted V"
                };
                format!(
                    r#"theorem variantChecks : {success} ∧ {factors} = true := by
{proof}

theorem V_some : {success} := variantChecks.1
theorem facOk : {factors} = true := variantChecks.2"#
                )
            } else {
                format!("theorem V_some : {success} := by\n{proof}")
            };
            m.emit(&format!(
                r#"set_option maxHeartbeats 0 in
def fams : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies T {fuel}).getD []

def V : List Tamarin.Semantics.Rule := (checkVariants T {budget} {fuel} fams).getD []

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
{checks}

theorem V_eq : checkVariants T {budget} {fuel} fams = .some V := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp V_some
  simp [V, hv]"#
            ))?;
        } else {
            m.emit(
                r#"def V : List Tamarin.Semantics.Rule := T.rules
theorem triv : trivialVariants T = true := by decide +kernel"#,
            )?;
        }
        if !self.labelled {
            m.emit("def T' : Tamarin.Semantics.Theory := T.withRules V")?;
        }
        let sig = match family {
            Family::Fragment => {
                format!("theorem frag : certFragment {theory} = true := by native_decide")
            }
            Family::Ac => "theorem sigOk : sigCertBOk T.sig = true := by native_decide".into(),
            Family::Dh => "theorem dhOk : DH.sigDHB T.sig = true := by native_decide".into(),
        };
        let mut checks = sig;
        if !frag {
            checks.push_str(&format!(
                r#"
theorem rulesOk : T.rules.all (Tamarin.Semantics.Rule.inFragment T.sig) = true := by decide +kernel
theorem resOk : {theory}.restrictions.all noKU = true := by decide +kernel"#
            ));
        }
        checks.push_str(
            r#"
theorem pair : pairingOk T.sig = true := by decide +kernel
theorem ground : groundRhsOk T.sig = true := by native_decide"#,
        );
        if frag {
            checks.push_str(
                r#"
theorem confC : Tamarin.equationsCheckC T.sig.rules = true := by decide +kernel
theorem sigB : SigCertB T.sig := (SigCert.of_theory frag).toB"#,
            );
        } else if !dh {
            checks.push_str("\ntheorem sigB : SigCertB T.sig := sigCertB_of_ok sigOk");
        }
        m.emit(&checks)?;
        if !frag && !dh {
            m.emit(&format!(
                r#"theorem chk : sigChecks T.sig {budget} = true := by
  have h := V_some
  unfold checkVariants at h
  split at h
  · assumption
  · contradiction"#
            ))?;
        }
        let nat = if dh {
            "(DH.SigDH.of_check dhOk).alg.nat"
        } else {
            "sigB.nat"
        };
        let (arg, complete) = if !frag {
            ("hci", format!("variantsComplete_of_check {nat} hci V_eq"))
        } else {
            ("_hci", "sigB.variantsComplete_of_trivial triv".into())
        };
        let proof = match family {
            Family::Fragment => "Evidence.of_fragment frag (hvc hci) pair ground confC hci",
            Family::Ac => "Evidence.of_ac sigOk chk rulesOk resOk (hvc hci) pair ground hci",
            Family::Dh => "Evidence.of_dh dhOk chk rulesOk resOk (hvc hci) facOk pair ground hci",
        };
        let proof = if self.redundant_ku {
            format!("Evidence.of_redundant redundant ({proof})")
        } else {
            proof.into()
        };
        let binders = self.binders();
        let nd = self.nd();
        let unifier = self.unifier();
        m.emit(&format!(
            r#"theorem hvc {BASE} ({arg} : ConstInj PN) : VariantsComplete FN PN T V :=
  {complete}"#
        ))?;
        m.emit(&format!(
            r#"/-- Equational theory, unifier contract and normal-form theorem for the variants. -/
theorem E {binders} (hci : ConstInj PN) :
    Evidence FN PN T V ({unifier}){nd} :=
  {proof}"#
        ))
    }
}
