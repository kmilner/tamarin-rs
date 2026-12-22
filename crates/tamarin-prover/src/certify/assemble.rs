//! Assemble: stream the evidence and its public theorems to a single Lean
//! module, in the layout of `docs/certificate-lean-module.md`.
use super::lean::{print_axioms, root, theorem, Block, Names};
use super::{Claim, Evidence, Family, Plan, Restrictions, TraceKind, Verdict, AUTO, MEMBER};
use std::collections::{BTreeMap, BTreeSet};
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

    /// Write the shared theory in dependency order without copying the JSON payloads.
    fn records(&mut self, key: &str, path: &Path) -> io::Result<()> {
        let text = std::fs::read_to_string(path)?;
        let hashes = raw_delimiter(text.as_bytes())?;
        let records = ordered_records(&text)?;
        self.separate()?;
        self.text(&format!("def {key} : String := r{hashes}\""))?;
        for line in records {
            writeln!(self.out, "{line}")?;
        }
        self.text(&format!("\"{hashes}\n"))
    }
}

/// Workers append records as they finish. Emit the header and rules first,
/// then the least digest whose source dependencies have all been written.
fn ordered_records(text: &str) -> io::Result<Vec<&str>> {
    #[derive(serde::Deserialize)]
    struct Record<'a> {
        digest: &'a str,
        #[serde(borrow)]
        source: Option<Source<'a>>,
    }
    #[derive(serde::Deserialize)]
    struct Source<'a> {
        #[serde(borrow)]
        refs: Vec<&'a str>,
    }

    let mut lines = text.lines();
    let header = lines
        .next()
        .ok_or_else(|| io::Error::other("missing theory header"))?;
    let mut out = vec![header];
    let mut waiting = BTreeMap::new();
    let mut users = BTreeMap::<_, Vec<_>>::new();
    let mut ready = BTreeSet::new();
    for line in lines.filter(|l| !l.is_empty()) {
        let Record { digest, source } = serde_json::from_str(line)?;
        let Some(source) = source else {
            out.push(line);
            continue;
        };
        if waiting.insert(digest, (line, source.refs.len())).is_some() {
            return Err(io::Error::other("duplicate source digest"));
        }
        if source.refs.is_empty() {
            ready.insert(digest);
        }
        for dependency in source.refs {
            users.entry(dependency).or_default().push(digest);
        }
    }
    out[1..].sort_unstable();
    while let Some(digest) = ready.pop_first() {
        out.push(waiting.remove(digest).unwrap().0);
        for user in users.remove(digest).unwrap_or_default() {
            let (_, remaining) = waiting.get_mut(user).unwrap();
            *remaining -= 1;
            if *remaining == 0 {
                ready.insert(user);
            }
        }
    }
    if !waiting.is_empty() {
        return Err(io::Error::other("missing or cyclic source reference"));
    }
    Ok(out)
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
        } else if self.numeric {
            "numericUnifier T.sig"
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
        let (mut vacuous, mut natural) = (false, false);
        let (mut trace, mut annotated, mut construction) = (false, false, false);
        for c in &self.claims {
            match &c.via {
                Evidence::Proof { .. } => proofs.push(c),
                Evidence::Construction { .. } => construction = true,
                Evidence::Trace { kind, .. } => {
                    trace = true;
                    annotated |= *kind == TraceKind::AnnotatedWitness;
                }
                Evidence::Vacuous { .. } => vacuous = true,
                Evidence::NaturalProof(_) => natural = true,
            }
        }
        let replay = trace || natural;
        let algebra = !proofs.is_empty() || annotated || construction;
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
            "/- Generated by tamarin-rs {}\n   {records}Check with lake env lean. -/\nimport Tamarin.DSL\nimport TamarinCertCore.Version",
            comment_text(crate::cli::PROVENANCE).replace('\n', "\n   "),
        );
        let ordinary = self.claims.iter().any(|c| {
            matches!(
                c.verdict,
                Verdict::Certified | Verdict::Attack | Verdict::NoTrace
            )
        });
        for (needed, module) in [
            (ordinary, "TamarinCertCore.TraceResult"),
            (algebra, "TamarinCert.Report"),
            (vacuous, "TamarinCertCore.Vacuity"),
            (construction, "TamarinDyLean.Cert.GraphReplay"),
            (self.labelled, "TamarinCert.SourceLabels"),
            (
                self.restrictions != Restrictions::Ordinary,
                "TamarinCertCore.Redundant",
            ),
            (natural, "TamarinCertCore.NatReplay"),
            (natural, "TamarinDyLean.Cert.NatOrder"),
            (natural, "TamarinDyLean.Cert.RuleInvariant"),
            (replay, "TamarinDyLean.Replay.Semantics"),
            (annotated, "TamarinCertCore.Annotated"),
        ] {
            if needed {
                header.push_str(&format!("\nimport {module}"));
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
        // The batch refers to the variant rules. Define both before
        // proving their checks so native evaluation can share the rules.
        let certified = || {
            Block::new(names.certified())
                .open(concat!(
                    "Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder ",
                    "Tamarin.Cert.Algebra Tamarin.Cert.NormalForm"
                ))
                .option("maxRecDepth", 100000)
        };
        if algebra {
            m.block(certified(), |m| {
                self.theory_data(m)?;
                if let Some(Evidence::Proof { theory, .. }) = proofs.first().map(|c| &c.via) {
                    self.theory(m, theory)?;
                }
                Ok(())
            })?;
        }
        let graphs = self.proofs(m, &proofs)?;
        if algebra {
            m.block(certified(), |m| self.evidence(m, proofs.len()))?;
        }
        if replay {
            m.emit(&format!("#tamarin_dylean {ns}.deep as {}", names.replay()))?;
            m.block(Block::new(names.replay()), |m| {
                m.emit(&format!(
                    "#tamarin_model_correspondence\ntheorem theoryData_eq : theoryData = {} := rfl",
                    names.deep()
                ))
            })?;
        }
        let mut executions = BTreeMap::new();
        for c in &self.claims {
            if let Some(proof) = graphs.get(c.name.as_str()) {
                self.graph(m, proof)?;
            } else {
                self.direct(m, c, &mut executions)?;
            }
        }
        Ok(())
    }

    fn direct<'a>(
        &self,
        m: &mut Module,
        c: &'a Claim,
        executions: &mut BTreeMap<&'a str, String>,
    ) -> io::Result<()> {
        let names = self.names();
        let (deep, target) = (names.deep(), c.target(names));
        let proof = match &c.via {
            Evidence::Vacuous { refuted } => {
                let theorem = if *refuted { "noTrace" } else { "holds" };
                format!(
                    "Tamarin.Cert.Vacuity.{theorem} {deep} {target} {MEMBER} rfl (by decide +kernel)"
                )
            }
            Evidence::Construction { rows, exists } => {
                let block = Block::new(names.certified_lemma(&c.ident))
                    .open("Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm")
                    .open(names.certified());
                let neg = if *exists { "" } else { "¬ " };
                m.block(block, |m| {
                    m.emit(&format!(
                        r#"def rows : List Replay.Event :=
  {rows}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem annotated : {neg}HoldsOnRestrictedAnnotations FV PV T V NDSpec.std {target} := by
  have ev := E (FN := FV) (PN := PV) (fun _ _ h => String.toByteArray_inj.1 h)
  exact Replay.sound (T := T) (V := V) (L := {target}) (rows := rows) (b := {exists})
    sigB ev.eqFacts ev.sound pair rfl (by native_decide)"#
                    ))
                })?;
                return m.emit(&print_axioms(&c.public_decl(names)));
            }
            Evidence::NaturalProof(paths) => {
                let failure = super::lean_string(&format!(
                    "natural-number proof did not close for {}",
                    c.name
                ));
                // The order tactic can unfold the entire theory. Try the
                // checked rule invariant before paying that cost.
                let steps = paths
                    .iter()
                    .map(|path| {
                        let tags = path
                            .iter()
                            .map(|name| super::lean_string(name))
                            .collect::<Vec<_>>();
                        format!("[{}]", tags.join(", "))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    r#"by
     first
     | exact Tamarin.Cert.NatReplay.sound (T := {deep}) (L := {target}) (ps := [{steps}])
         (by intro _ n; constructor <;> rfl) rfl (by native_decide)
     | exact Tamarin.Cert.RuleInvariant.sound (T := {deep}) (L := {target})
         (TamarinDyLean.SigOK.of_fragment bytes_disjoint confluent
           (TamarinDyLean.parts_of_report fragment).1)
         rfl (by intro _ n; constructor <;> rfl) rfl (by native_decide)
     | certify_nat_order {deep} {target}
     | fail {failure}"#
                )
            }
            Evidence::Trace {
                execution,
                conclusion,
                kind,
            } => {
                let sub = names.replay_lemma(&c.ident);
                // Share only byte-identical executions within this theory.
                // Each lemma still evaluates its own formula on that trace.
                m.block(Block::new(&sub).open("DY Tamarin"), |m| {
                    if let Some(first) = executions.get(execution.as_str()) {
                        m.emit(&format!(
                            "open {} (finalTrace reachable linear restrictions_hold)",
                            root(first)
                        ))?;
                    } else {
                        executions.insert(execution, sub.clone());
                        m.separate()?;
                        m.text(execution)?;
                    }
                    m.text(conclusion)?;
                    m.text("\n")
                })?;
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
        let (verdict, neg) = match c.verdict {
            Verdict::Certified => ("certified", ""),
            Verdict::Attack => ("attack", "¬ "),
            Verdict::NoTrace => ("noTrace", "¬ "),
            Verdict::Annotated | Verdict::Source => unreachable!("expected a trace verdict"),
        };
        let public = c.public_decl(names);
        let result = format!("{public}.result");
        let deep = names.deep();
        let ty = format!("Tamarin.Cert.TraceResult {deep} {target} .{verdict}");
        let evidence =
            format!("⟨{MEMBER}, by decide +kernel, by decide +kernel, rfl,\n   {proof}⟩");
        // These proofs resolve declarations relative to the replay model.
        if matches!(c.via, Evidence::NaturalProof(_)) {
            m.block(Block::new(names.replay()), |m| {
                let decl = theorem(&root(&result), &ty, &evidence);
                m.emit(&format!("set_option maxHeartbeats 1000000 in\n{decl}"))
            })?;
        } else {
            m.emit(&theorem(&result, &ty, &evidence))?;
        }
        let statement = format!("{neg}{}", names.item(&c.ident));
        m.emit(&theorem(
            &public,
            &statement,
            &format!("{}.proof", root(&result)),
        ))?;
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
    use super::{comment_text, ordered_records, raw_delimiter};
    use std::io::BufReader;

    #[test]
    fn records_follow_dependencies_then_digest() {
        let header = r#"{"version":8,"theory":"T"}"#;
        let rules = r#"{"digest":"r","rules":{}}"#;
        let a = r#"{"digest":"a","source":{"refs":["b"]}}"#;
        let b = r#"{"digest":"b","source":{"refs":[]}}"#;
        let c = r#"{"digest":"c","source":{"refs":[]}}"#;
        for records in [[b, a, c], [c, b, a], [b, c, a]] {
            let text = [header, rules]
                .into_iter()
                .chain(records)
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(ordered_records(&text).unwrap(), [header, rules, b, a, c]);
        }
        let cycle = r#"{"digest":"b","source":{"refs":["a"]}}"#;
        for records in [vec![a], vec![a, cycle], vec![b, b]] {
            let text = [header, rules]
                .into_iter()
                .chain(records)
                .collect::<Vec<_>>()
                .join("\n");
            assert!(ordered_records(&text).is_err());
        }
    }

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
            comment_text("feature/x (branch a-b)"),
            "feature/x (branch a-b)"
        );
    }
}
