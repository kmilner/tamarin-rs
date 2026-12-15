//! Assemble: stream the evidence and its public theorems to a single Lean
//! module, in the layout of `docs/certificate-lean-module.md`.
use super::lean::{print_axioms, root, theorem, Block, Names};
use super::{Claim, Evidence, Family, Plan, TraceKind, Verdict, AUTO, MEMBER};
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Seek, Write};
use std::path::Path;

mod evidence;
mod proofs;

/// The module is a sequence of chunks separated by one blank line: the
/// header of a namespace block, a declaration or a group of related ones,
/// the end of a block, or a top-level command.
struct Module {
    out: BufWriter<File>,
    started: bool,
}

impl Module {
    fn text(&mut self, text: &str) -> io::Result<()> {
        self.out.write_all(text.as_bytes())
    }

    fn separate(&mut self) -> io::Result<()> {
        if self.started {
            self.text("\n")?;
        }
        self.started = true;
        Ok(())
    }

    fn emit(&mut self, code: &str) -> io::Result<()> {
        self.separate()?;
        self.text(code.trim_matches('\n'))?;
        self.text("\n")
    }

    /// A `namespace … end` block around what `body` writes.
    fn block(
        &mut self,
        block: Block,
        body: impl FnOnce(&mut Self) -> io::Result<()>,
    ) -> io::Result<()> {
        self.emit(&block.head())?;
        body(self)?;
        self.emit(&format!("end {}", block.name))
    }

    /// Stream a file into a raw string literal that no quote in it can end.
    fn export(&mut self, key: &str, path: &Path) -> io::Result<()> {
        let mut file = File::open(path)?;
        let hashes = raw_delimiter(BufReader::new(&file))?;
        file.rewind()?;
        self.separate()?;
        self.text(&format!("def {key} : String := r{hashes}\""))?;
        io::copy(&mut file, &mut self.out)?;
        self.text(&format!("\"{hashes}\n"))
    }
}

/// Lean closes a raw literal at a quote followed by its delimiter. Scan
/// the scratch file in bounded space, carrying a partial match across reads.
fn raw_delimiter(mut input: impl BufRead) -> io::Result<String> {
    let mut width = 1;
    let mut matched = 0; // quote plus any following hashes
    loop {
        let chunk = input.fill_buf()?;
        if chunk.is_empty() {
            return Ok("#".repeat(width));
        }
        // Most JSON contains no hashes. Only a final quote can still match.
        if !chunk.contains(&b'#') {
            matched = usize::from(chunk.ends_with(b"\""));
        } else {
            for b in chunk {
                matched = match b {
                    b'"' => 1,
                    b'#' if matched > 0 => matched + 1,
                    _ => 0,
                };
                width = width.max(matched);
            }
        }
        let len = chunk.len();
        input.consume(len);
    }
}

impl Plan {
    pub(super) fn assemble(&self, file: File) -> io::Result<()> {
        let mut m = Module {
            out: BufWriter::new(file),
            started: false,
        };
        self.write(&mut m)?;
        m.out.flush()
    }
}

const BASE: &str = "{FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]";

impl Plan {
    fn names(&self) -> Names<'_> {
        Names::new(&self.ns)
    }

    fn binders(&self) -> String {
        if self.family == Family::Fragment {
            BASE.into()
        } else {
            format!("{BASE} [Nonempty FN]")
        }
    }

    /// The unifier the proof logs are checked with: syntactic for the
    /// free fragment, otherwise modulo the signature's equations.
    fn unifier(&self) -> &'static str {
        if self.family == Family::Fragment {
            "synUnifier"
        } else {
            "hybridUnifier T.sig"
        }
    }

    fn nd(&self) -> &'static str {
        if self.family == Family::Dh {
            " NDSpec.dh"
        } else {
            ""
        }
    }

    fn deduction(&self) -> &'static str {
        if self.family == Family::Dh {
            "NDSpec.dh"
        } else {
            "NDSpec.std"
        }
    }

    fn write(&self, m: &mut Module) -> io::Result<()> {
        let ns = &self.ns;
        // Keep the imports in step with the evidence used in this module.
        let mut proofs = Vec::new();
        let (mut vacuous, mut order, mut origin) = (false, false, false);
        let (mut trace, mut annotated) = (false, false);
        for c in &self.claims {
            match &c.via {
                Evidence::Proof { .. } => proofs.push(c),
                Evidence::Trace { kind, .. } => {
                    trace = true;
                    annotated |= *kind == TraceKind::AnnotatedWitness;
                }
                Evidence::Vacuous { .. } => vacuous = true,
                Evidence::NaturalOrder => order = true,
                Evidence::ActionOrigin => origin = true,
            }
        }
        let replay = trace || order || origin;
        let algebra = !proofs.is_empty() || annotated;
        // (only proof logs embed records)
        let records = if proofs.is_empty() {
            String::new()
        } else {
            format!(
                "Proof records in certificate format {}. ",
                tamarin_theory::constraint::solver::cert::CERT_FORMAT_VERSION
            )
        };
        let mut header = format!(
            "/- Generated by tamarin-rs {}\n   {records}Check with Lean in TamarinDyLean. -/\nimport Tamarin.DSL",
            comment_text(crate::cli::PROVENANCE).replace('\n', "\n   "),
        );
        for (needed, module) in [
            (algebra, "Cert.Report"),
            (
                algebra && self.family != Family::Fragment,
                "Cert.Algebra.Literal",
            ),
            (
                algebra && self.family == Family::Dh,
                "Cert.Algebra.DHBuiltins",
            ),
            (vacuous, "Cert.Vacuity"),
            (origin, "Cert.ActionOrigin"),
            (self.labelled, "Cert.SourceLabels"),
            (self.redundant_ku, "Cert.Redundant"),
            (order, "Cert.NatOrder"),
            (replay, "Replay.Semantics"),
            (annotated, "Cert.Annotated"),
        ] {
            if needed {
                header.push_str(&format!("\nimport TamarinDyLean.{module}"));
            }
        }
        m.emit(&header)?;
        m.emit(&self.model)?;
        let names = self.names();
        if let Some(formula) = &self.source_formula {
            m.block(Block::new(names.certified()), |m| {
                m.emit(&format!(
                    r#"theory GeneratedSources
begin
lemma {AUTO} [sources]:
  all-traces "{formula}"
end
#end_spthy"#
                ))
            })?;
        }
        if algebra {
            // The theory-wide evidence, and the theory file of the proofs.
            let block = Block::new(names.certified())
                .open("Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra Tamarin.Cert.NormalForm")
                .option("maxRecDepth", 100000);
            m.block(block, |m| {
                self.evidence(m)?;
                // Every proof record refers to the same theory file.
                match proofs.first().map(|c| &c.via) {
                    Some(Evidence::Proof { theory, .. }) => self.theory(m, theory),
                    _ => Ok(()),
                }
            })?;
        }
        let graphs = self.proofs(m, &proofs)?;
        if replay {
            m.emit(&format!("#tamarin_dylean {ns}.deep as {}", names.replay()))?;
            m.block(Block::new(names.replay()), |m| {
                m.emit(&format!(
                    "#tamarin_model_correspondence\ntheorem theoryData_eq : theoryData = {} := rfl",
                    names.deep()
                ))
            })?;
        }
        for c in &self.claims {
            if let Some(proof) = graphs.get(c.name.as_str()) {
                self.graph(m, proof)?;
            } else {
                self.direct(m, c)?;
            }
        }
        Ok(())
    }

    fn direct(&self, m: &mut Module, c: &Claim) -> io::Result<()> {
        let names = self.names();
        let (deep, target) = (names.deep(), c.target(names));
        let proof = match &c.via {
            Evidence::Vacuous { refuted } => {
                let theorem = if *refuted { "noTrace" } else { "holds" };
                format!(
                    "Tamarin.Cert.Vacuity.{theorem} {deep} {target} {MEMBER} rfl (by decide +kernel)"
                )
            }
            Evidence::NaturalOrder => format!("by certify_nat_order {deep} {target}"),
            Evidence::ActionOrigin => format!("by certify_origin_no_trace {deep} {target}"),
            Evidence::Trace { code, kind } => {
                let sub = names.replay_lemma(&c.ident);
                m.block(Block::new(&sub).open("DY Tamarin"), |m| m.emit(code))?;
                match kind {
                    TraceKind::Witness => format!("{sub}.proof"),
                    TraceKind::Attack => format!("{sub}.refutation"),
                    TraceKind::AnnotatedWitness => {
                        return self.annotated_witness(m, c, &target, &sub)
                    }
                }
            }
            Evidence::Proof { .. } => unreachable!("every proof log is in the batch"),
        };
        self.theorem(m, c, &target, &proof)
    }

    /// The claim's public theorem about the embedded lemma `target`.
    fn theorem(&self, m: &mut Module, c: &Claim, target: &str, proof: &str) -> io::Result<()> {
        let names = self.names();
        let neg = match c.verdict {
            Verdict::Attack | Verdict::NoTrace => "¬ ",
            _ => "",
        };
        let public = c.public_decl(names);
        let statement = format!(
            "{neg}Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV {} {target}",
            names.deep()
        );
        // The two tactics resolve declarations relative to the replay model.
        if matches!(c.via, Evidence::NaturalOrder | Evidence::ActionOrigin) {
            m.block(Block::new(names.replay()), |m| {
                let decl = theorem(&root(&public), &statement, proof);
                m.emit(&format!("set_option maxHeartbeats 1000000 in\n{decl}"))
            })?;
        } else {
            m.emit(&theorem(&public, &statement, proof))?;
        }
        m.emit(&print_axioms(&public))
    }

    fn annotated_witness(
        &self,
        m: &mut Module,
        c: &Claim,
        target: &str,
        sub: &str,
    ) -> io::Result<()> {
        let names = self.names();
        let nd = self.deduction();
        let block = Block::new(names.certified_lemma(&c.ident))
            .open("Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm")
            .open(names.certified());
        m.block(block, |m| {
            m.emit(&format!(
                r#"set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supplied : annotatedKnowledge {nd} (T.withRules V) := by native_decide"#
            ))?;
            m.emit(&format!(
                r#"set_option maxHeartbeats 0 in
theorem annotated : WitnessOnAnnotations FV PV T V {nd} {target} :=
  (E (FN := FV) (PN := PV) (fun _ _ h => String.toByteArray_inj.1 h)).coverage.witness
    (L := {target}) supplied rfl (by decide +kernel) (by decide +kernel) {sub}.sent"#
            ))
        })?;
        m.emit(&print_axioms(&c.public_decl(names)))
    }
}

/// `text` for a Lean block comment: a space between each `/` and `-` that
/// touch, so that it neither closes the comment (`-/`) nor opens a nested
/// one (`/-`, as Lean block comments nest); a branch name can have either.
fn comment_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut prev = None;
    for ch in text.chars() {
        if matches!((prev, ch), (Some('/'), '-') | (Some('-'), '/')) {
            out.push(' ');
        }
        out.push(ch);
        prev = Some(ch);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{comment_text, raw_delimiter};
    use std::io::BufReader;

    #[test]
    fn raw_delimiter_handles_hashes_across_buffer_boundaries() {
        for (text, want) in [
            ("", "#"),
            ("###\"λ\"", "#"),
            ("λ\"#\"####", "#####"),
            ("\"\"###\n#####\"#", "####"),
        ] {
            for capacity in 1..=text.len() + 1 {
                let input = BufReader::with_capacity(capacity, text.as_bytes());
                assert_eq!(raw_delimiter(input).unwrap(), want);
            }
        }
    }

    #[test]
    fn comment_text_neither_opens_nor_closes_a_comment() {
        for name in ["fix/-x", "fix-/x", "a/-/b", "-/-", "/-/"] {
            let text = comment_text(name);
            assert!(
                !text.contains("/-") && !text.contains("-/"),
                "{name}: {text}"
            );
            assert_eq!(text.replace(' ', ""), name);
        }
        assert_eq!(
            comment_text("cert-export/x (branch a-b)"),
            "cert-export/x (branch a-b)"
        );
    }
}
