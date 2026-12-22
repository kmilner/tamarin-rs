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
    /// Every replay in the session has the same immutable classified rules.
    /// Retain just the digest and the JSON line for the theory file.
    pub(super) rules: OnceLock<Arc<(String, String)>>,
    pub(super) table: Mutex<SourceTable>,
    /// Records already flushed to the current theory file. Writers share
    /// these digests only after the referenced records are on disk.
    pub(super) published: Mutex<PublishedTheory>,
}

/// One private file per export. The session mutex serializes lemma writers.
/// Never reuse files from another session, even if their names coincide.
#[derive(Debug, Default)]
pub(super) struct PublishedTheory {
    pub(super) path: std::path::PathBuf,
    pub(super) have: std::collections::BTreeSet<String>,
}

impl PublishedTheory {
    pub(super) fn append(
        &mut self,
        path: &std::path::Path,
        theory: &str,
        records: Vec<(String, String)>,
    ) -> std::io::Result<()> {
        use std::io::Write;
        if records.is_empty() {
            return Ok(());
        }
        let first = self.have.is_empty();
        let file = std::fs::OpenOptions::new()
            .create_new(first)
            .append(true)
            .open(path)?;
        let mut w = std::io::BufWriter::new(file);
        if first {
            writeln!(
                w,
                "{}",
                json!({"version": CERT_FORMAT_VERSION, "theory": theory})
            )?;
        }
        for (digest, line) in records {
            if self.have.insert(digest) {
                writeln!(w, "{line}")?;
            }
        }
        w.flush()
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
    reasons: OnceLock<std::collections::BTreeSet<FragmentIssue>>,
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
    pub(super) fn reasons(&self) -> &std::collections::BTreeSet<FragmentIssue> {
        self.reasons.get_or_init(|| {
            let mut scan = Outside::default();
            collect_outside(&self.goal, &mut scan.reasons);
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
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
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
