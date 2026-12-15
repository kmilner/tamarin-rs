//! Precomputed sources and the export session: what a source keeps for
//! export, and `CertSession` with its table of sources and the theory file
//! it last wrote.

use super::*;

/// What the export keeps with a precomputed source: which set it belongs to
/// and the branches its precomputation dropped.
#[derive(Debug)]
pub(crate) struct SourceCert {
    refined: bool,
    derivation: Option<Arc<Derivation>>,
    /// The source's number in the session's table, once it has one.
    id: OnceLock<usize>,
}

/// The branches dropped and the sources applied while a source was
/// precomputed, pass by pass.
#[derive(Debug)]
pub(crate) struct Derivation {
    before: Option<Arc<Derivation>>,
    pub(super) pruned: Vec<Pruned>,
    pub(super) used: Vec<usize>,
}

impl Derivation {
    /// `before` followed by what `sink` recorded (`before` itself if that
    /// is nothing).
    fn extend(before: Option<Arc<Derivation>>, sink: &CertSink) -> Option<Arc<Derivation>> {
        let pruned = sink.drain();
        let used = sink.drain_sources();
        if pruned.is_empty() && used.is_empty() {
            return before;
        }
        Some(Arc::new(Derivation {
            before,
            pruned,
            used,
        }))
    }

    /// The passes, oldest first.
    pub(super) fn parts(this: &Option<Arc<Derivation>>) -> Vec<&Derivation> {
        let mut parts = Vec::new();
        let mut next = this.as_deref();
        while let Some(part) = next {
            parts.push(part);
            next = part.before.as_deref();
        }
        parts.reverse();
        parts
    }
}

impl SourceCert {
    /// The source of the first pass of a set, whose precomputation recorded
    /// into `sink`.
    pub fn initial(refined: bool, sink: &CertSink) -> Arc<Self> {
        Arc::new(SourceCert {
            refined,
            derivation: Derivation::extend(None, sink),
            id: OnceLock::new(),
        })
    }

    /// The source that a pass of the saturation computes from this one,
    /// recording into `sink`.
    pub fn next_pass(&self, sink: &CertSink) -> Arc<Self> {
        Arc::new(SourceCert {
            refined: self.refined,
            derivation: Derivation::extend(self.derivation.clone(), sink),
            id: OnceLock::new(),
        })
    }

    /// This source's derivation for a source of the given set.
    pub fn in_set(&self, refined: bool) -> Arc<Self> {
        Arc::new(SourceCert {
            refined,
            derivation: self.derivation.clone(),
            id: OnceLock::new(),
        })
    }
}

/// What the export needs for a whole prover session: the precomputed
/// sources that proofs apply.
#[derive(Debug, Default)]
pub struct CertSession {
    /// The certificates are for the Lean checker (`--cert out.lean`): a
    /// clash is only noted, as Lean reconstructs it from the proof state
    /// (the raw export keeps both sides for inspection), and a source record leaves out the premise candidates
    /// that Lean checks itself ([`LogTable::implicit_premise`]).
    pub(in crate::constraint::solver) lean: bool,
    /// Every replay in the session has the same immutable classified rules.
    /// Retain just the digest and the JSON line for the theory file.
    pub(super) rules: OnceLock<Arc<(String, String)>>,
    pub(super) table: Mutex<SourceTable>,
    /// Records already flushed to the current theory file. Writers share
    /// these digests only after the referenced records are on disk.
    pub(super) published: Mutex<PublishedTheory>,
}

/// What a session knows of the theory file it wrote last.
#[derive(Debug, Default)]
pub(super) struct PublishedTheory {
    path: std::path::PathBuf,
    /// The size of the file when it was last read or written.
    read: u64,
    /// The digests of the records the file then had.
    pub(super) have: std::collections::BTreeSet<String>,
}

impl PublishedTheory {
    /// Whether nothing changed the file `path` since it was last read or
    /// written (by its size): then it has the records of `have`.
    pub(super) fn current(&self, path: &std::path::Path) -> bool {
        self.path == path && self.read != 0 && path.metadata().is_ok_and(|m| m.len() == self.read)
    }

    /// Add the records that `records` makes, given the digests of the
    /// records the theory file `path` has, to the file (JSON Lines: the
    /// header `{"version": 7, "theory"}`, then one record per line), those
    /// it does not have yet, under an exclusive lock: lemmas of one theory
    /// proved by several processes share it.  Of a file read or written
    /// before, only what was added since is read.  `Ok(Err(_))` if
    /// `records` fails; then nothing is written.
    pub(super) fn store(
        &mut self,
        path: &std::path::Path,
        theory: &str,
        records: impl FnOnce(
            &std::collections::BTreeSet<String>,
        ) -> Result<Vec<(String, String)>, String>,
    ) -> std::io::Result<Result<(), String>> {
        use std::io::{BufRead, Seek, Write};
        let mut f = std::fs::OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .open(path)?;
        f.lock()?;
        let header = json!({"version": CERT_FORMAT_VERSION, "theory": theory}).to_string();
        let len = f.metadata()?.len();
        let mut line = String::new();
        // the same file, grown since by records of other writers
        let resume = self.path == path && self.read != 0 && self.read <= len && {
            f.seek(std::io::SeekFrom::Start(0))?;
            std::io::BufReader::new(&f).read_line(&mut line)?;
            line.strip_suffix('\n') == Some(header.as_str())
        };
        if !resume {
            self.have.clear();
        }
        let mut first = resume.then(|| header.clone());
        f.seek(std::io::SeekFrom::Start(if resume { self.read } else { 0 }))?;
        let mut reader = std::io::BufReader::new(&f);
        line.clear();
        while reader.read_line(&mut line)? != 0 {
            // A killed writer can leave a digest prefix without its record.
            if !line.ends_with('\n') {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    format!("incomplete certificate record in {}", path.display()),
                ));
            }
            if first.is_none() {
                first = Some(line.trim_end().to_owned());
            } else if let Some(d) = line
                .strip_prefix("{\"digest\":\"")
                .and_then(|r| r.get(..71))
            {
                self.have.insert(d.to_string());
            }
            line.clear();
        }
        drop(reader);
        // a file of another format or theory: start it again
        let restart = first.as_deref() != Some(header.as_str());
        if restart {
            self.have.clear();
        }
        let new = match records(&self.have) {
            Ok(new) => new,
            Err(e) => return Ok(Err(e)),
        };
        let mut w = std::io::BufWriter::new(&f);
        if restart {
            f.set_len(0)?;
            writeln!(w, "{header}")?;
        }
        for (digest, line) in &new {
            if self.have.insert(digest.clone()) {
                writeln!(w, "{line}")?;
            }
        }
        w.flush()?;
        drop(w);
        self.path = path.to_owned();
        self.read = f.metadata()?.len();
        f.unlock()?;
        Ok(Ok(()))
    }
}

#[derive(Debug, Default)]
pub(super) struct SourceTable {
    pub(super) entries: Vec<Arc<SourceEntry>>,
    /// The number of each source by what tells it from others (see
    /// [`CertSession::source_id`]).
    by_key: BTreeMap<SourceKey, usize>,
}

/// The set, the goal (as JSON text), the identities of the case logs and of
/// the derivation of a source.  The table keeps all of them alive, so the
/// addresses name them.
type SourceKey = (bool, String, Vec<(usize, Vec<usize>)>, usize);

#[derive(Debug)]
pub(super) struct SourceEntry {
    pub(super) goal: Value,
    pub(super) refined: bool,
    pub(super) cases: Vec<Events>,
    pub(super) derivation: Option<Arc<Derivation>>,
    /// See [`refs`](Self::refs).
    refs: OnceLock<Vec<usize>>,
    /// See [`reasons`](Self::reasons).
    reasons: OnceLock<std::collections::BTreeSet<String>>,
    /// The digest of the source's record in the theory file
    /// ([`source_digest`]).
    pub(super) digest: OnceLock<String>,
}

impl SourceEntry {
    pub(super) fn new(
        goal: Value,
        refined: bool,
        cases: Vec<Events>,
        derivation: Option<Arc<Derivation>>,
    ) -> Self {
        SourceEntry {
            goal,
            refined,
            cases,
            derivation,
            refs: OnceLock::new(),
            reasons: OnceLock::new(),
            digest: OnceLock::new(),
        }
    }

    /// The sources of the session's table that this one refers to, in the
    /// order of first reference: those of its cases' logs, then those of
    /// its derivation, pass by pass.
    pub(super) fn refs(&self) -> &[usize] {
        self.refs.get_or_init(|| {
            let mut numbering = Numbering::default();
            for log in &self.cases {
                log.iter().for_each(|e| numbering.note_event(e));
            }
            for part in Derivation::parts(&self.derivation) {
                part.pruned.iter().for_each(|p| numbering.note_pruned(p));
                part.used.iter().for_each(|&r| numbering.note(r));
            }
            numbering.order
        })
    }

    /// What [`collect_outside`] reports of the source: of its goal, its
    /// cases' logs and the branches its derivation dropped.
    pub(super) fn reasons(&self) -> &std::collections::BTreeSet<String> {
        self.reasons.get_or_init(|| {
            let mut scan = Outside {
                logs: &[],
                seen: Vec::new(),
                blocks: SeenBlocks::default(),
                reasons: std::collections::BTreeSet::new(),
            };
            collect_outside(&self.goal, &mut scan);
            for log in &self.cases {
                collect_outside_events(log, &mut scan);
            }
            for part in Derivation::parts(&self.derivation) {
                part.pruned
                    .iter()
                    .for_each(|p| collect_outside_pruned(p, &mut scan));
            }
            scan.reasons
        })
    }
}

impl CertSession {
    /// A session for the raw export (`--cert-dir`).
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    pub(crate) fn for_lean() -> Arc<Self> {
        Arc::new(Self {
            lean: true,
            ..Self::default()
        })
    }

    /// The number of a source in the session's table, which `source` events
    /// and `pruned` entries refer to: `cert` is what the export keeps with
    /// the source, `src_goal` its goal and `cases` gives the logs of its
    /// cases.  The
    /// source gets its number the first time; another source with the same
    /// goal, set, case logs and derivation gets the same.
    pub(crate) fn source_id(
        &self,
        cert: &SourceCert,
        src_goal: &Goal,
        cases: impl FnOnce() -> Vec<Events>,
    ) -> usize {
        *cert.id.get_or_init(|| {
            let cases = cases();
            let goal = goal(src_goal);
            let key: SourceKey = (
                cert.refined,
                goal.to_string(),
                cases.iter().map(Events::identity).collect(),
                cert.derivation
                    .as_ref()
                    .map_or(0, |d| Arc::as_ptr(d) as usize),
            );
            let mut table = self.table.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(k) = table.by_key.get(&key) {
                return *k;
            }
            let k = table.entries.len();
            table.entries.push(Arc::new(SourceEntry::new(
                goal,
                cert.refined,
                cases,
                cert.derivation.clone(),
            )));
            table.by_key.insert(key, k);
            k
        })
    }

    pub(super) fn entries(&self) -> Vec<Arc<SourceEntry>> {
        self.table
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entries
            .clone()
    }
}

/// What the export of a source case's refinement needs: where the cases
/// that do not fit go, and the source's number.
#[derive(Debug, Clone)]
pub(crate) struct RefineCert {
    pub unfit: Arc<CertSink>,
    pub src: usize,
}

/// The reference to source `src` (of the session's table) in an event or
/// entry; the file writer puts the source's number in the file in its
/// place.
pub(crate) fn source_ref(src: usize) -> Value {
    json!({ SRC_REF: src })
}

/// The key of a reference to a source.
pub(super) const SRC_REF: &str = "$src";
