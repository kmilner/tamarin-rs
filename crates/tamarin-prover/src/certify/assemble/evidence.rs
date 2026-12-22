//! The per-theory evidence block (`docs/certificate-lean-module.md` §3):
//! one proof of the theory-wide algebra and normal-form hypotheses. The
//! caller opens the `Certified` namespace with `set_option maxRecDepth 100000`.
use super::{Family, Module, Plan, Restrictions, BASE};
use std::io;

const BUDGET: usize = 100;
// Variant search traverses all terms of a rule, even for small families.
const FUEL: usize = 500;

impl Plan {
    pub(super) fn theory_data(&self, m: &mut Module) -> io::Result<()> {
        m.emit(&format!(
            "def T : Tamarin.Semantics.Theory := {}",
            self.names().deep()
        ))?;
        if self.restrictions == Restrictions::Graph {
            m.emit("def S : Tamarin.Semantics.Theory := T.bookRestrictions")?;
        } else if self.restrictions == Restrictions::Redundant {
            m.emit(
                r#"-- Only the normal representation uses S. Each claim retains the original restrictions.
def S : Tamarin.Semantics.Theory := T.bookRestrictions
theorem redundant : T.redundantKU = true := by decide +kernel"#,
            )?;
        }
        if self.family == Family::Fragment {
            m.emit("def V : List Tamarin.Semantics.Rule := T.rules")?;
        } else if self.numeric {
            m.emit(&format!(
                "def V : List Tamarin.Semantics.Rule := (numericVariants T {FUEL}).getD []"
            ))?;
        } else {
            m.emit(&format!(
                "def V : List Tamarin.Semantics.Rule := (computeVariants T {BUDGET} {FUEL}).getD []"
            ))?;
        }
        if !self.labelled {
            m.emit("def T' : Tamarin.Semantics.Theory := T.withRules V")?;
        }
        Ok(())
    }

    /// Prove the variant conditions and each proof log's check.
    fn check_batch(&self, m: &mut Module, count: usize) -> io::Result<()> {
        let dh = self.family == Family::Dh;
        let frag = self.family == Family::Fragment;
        // Each native_decide starts its own evaluation. Prove both
        // conjuncts together so both checks use the same variant computation.
        let joint = !frag && !self.numeric && count > 0;
        if frag {
            m.emit("theorem triv : trivialVariants T = true := by decide +kernel")?;
        } else if !self.numeric {
            let variants = format!("computeVariants T {BUDGET} {FUEL}");
            let success = format!("({variants}).isSome = true");
            let factors = if self.bilinear {
                "DH.factorRestricted V T.sig.bp"
            } else {
                "DH.factorRestricted V"
            };
            let (name, goal) = if dh {
                ("variantChecks", format!("{success} ∧ {factors} = true"))
            } else {
                ("V_some", success.clone())
            };
            let checks = if joint {
                format!("theorem allChecks : ({goal}) ∧ _root_.CertReport.checkBatch batch0 = true := by native_decide\ntheorem {name} : {goal} := allChecks.1")
            } else {
                format!("theorem {name} : {goal} := by native_decide")
            };
            m.emit(&format!(
                "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n{checks}"
            ))?;
            if dh {
                m.emit(&format!(
                    r#"theorem V_some : {success} := variantChecks.1
theorem facOk : {factors} = true := variantChecks.2"#
                ))?;
            }
            m.emit(&format!(
                r#"theorem V_eq : {variants} = .some V := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp V_some
  simp [V, hv]"#
            ))?;
        }
        if count > 0 {
            let proof = if joint {
                "allChecks.2"
            } else {
                "by native_decide"
            };
            let mut code = format!(
                "theorem checks0 : _root_.CertReport.checkBatch batch0 = true := {proof}\n"
            );
            for k in 1..count {
                code.push_str(&format!(
                    "theorem checks{k} : _root_.CertReport.checkBatch batch{k} = true := _root_.CertReport.tail checks{}\n",
                    k - 1
                ));
            }
            m.emit(&code)?;
        }
        Ok(())
    }

    pub(super) fn evidence(&self, m: &mut Module, count: usize) -> io::Result<()> {
        let family = self.family;
        let dh = family == Family::Dh;
        let frag = family == Family::Fragment;
        let theory = if self.restrictions == Restrictions::Ordinary {
            "T"
        } else {
            "S"
        };
        self.check_batch(m, count)?;
        if self.numeric {
            let (ctor, graph) = if dh {
                ("Evidence.of_numericDH", "DH.GraphDH.of_check")
            } else {
                ("Evidence.of_numeric", "graphSig_of_ok")
            };
            let binders = self.binders();
            let nd = self.nd();
            let unifier = self.unifier();
            let covered = if self.restrictions == Restrictions::Graph {
                "S"
            } else {
                "T"
            };
            let evidence = format!(
                r#"{ctor} (T := {theory}) (budget := {BUDGET}) (fuel := {FUEL})
    ({graph} (by native_decide)) (by native_decide) (by native_decide)
    (by intro _ _; constructor <;> rfl) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (List.all_eq_true.mp (by native_decide : (elemSyms T.sig).all (fun f => T.sig.hasSym f 2) = true))
    (by native_decide) hci"#
            );
            let proof = if self.restrictions == Restrictions::Redundant {
                format!("Evidence.of_redundant redundant ({evidence})")
            } else {
                evidence
            };
            return m.emit(&format!(
                r#"set_option maxHeartbeats 0 in
theorem E {binders} (hci : ConstInj PN) :
    Evidence FN PN {covered} V ({unifier}){nd} :=
  {proof}"#
            ));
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
        if !frag {
            m.emit(&format!(
                r#"theorem chk : sigChecks T.sig {BUDGET} = true := by
  have h := V_some
  unfold computeVariants at h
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
            ("hci", format!("variantsComplete_of_compute {nat} hci V_eq"))
        } else {
            ("_hci", "sigB.variantsComplete_of_trivial triv".into())
        };
        let proof = match family {
            Family::Fragment => "Evidence.of_fragment frag (hvc hci) pair ground confC hci",
            Family::Ac => "Evidence.of_ac sigOk chk rulesOk resOk (hvc hci) pair ground hci",
            Family::Dh => "Evidence.of_dh dhOk chk rulesOk resOk (hvc hci) facOk pair ground hci",
        };
        let proof = if self.restrictions == Restrictions::Redundant {
            format!("Evidence.of_redundant redundant ({proof})")
        } else {
            proof.into()
        };
        let covered = if self.restrictions == Restrictions::Graph {
            "S"
        } else {
            "T"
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
    Evidence FN PN {covered} V ({unifier}){nd} :=
  {proof}"#
        ))
    }
}
