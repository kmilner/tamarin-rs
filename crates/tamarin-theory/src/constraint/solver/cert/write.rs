//! The writer: the numbering of the sources a file refers to, the log
//! table, the source and theory records, and the lemma file.

use super::*;

// ---------------------------------------------------------------------------
// References to sources, and the file writer
// ---------------------------------------------------------------------------

/// The sources of the session's table that a file refers to, numbered in
/// the order of first reference.
#[derive(Default)]
pub(super) struct Numbering {
    /// The number in the file of each source, by its number in the table.
    pub(super) ids: BTreeMap<usize, usize>,
    /// The sources in the order of their numbers in the file.
    pub(super) order: Vec<usize>,
    /// The blocks of the logs of dropped branches whose events were noted.
    seen: SeenBlocks,
}

impl Numbering {
    pub(super) fn note(&mut self, src: usize) {
        if !self.ids.contains_key(&src) {
            self.ids.insert(src, self.order.len());
            self.order.push(src);
        }
    }

    /// The references to sources in JSON text, in order.
    pub(super) fn note_text(&mut self, text: &str) {
        src_refs(text).into_iter().for_each(|k| self.note(k));
    }

    /// The references to sources in an event, in order.
    pub(super) fn note_event(&mut self, e: &EventText) {
        e.srcs().iter().for_each(|&k| self.note(k));
    }

    fn note_value(&mut self, v: &Value, logs: &[Events], skips: &[usize]) {
        if let Some(k) = log_ref(v) {
            if let Some(log) = logs.get(k) {
                let skip = skips.get(k).copied().unwrap_or(0);
                log.iter().skip(skip).for_each(|e| self.note_event(e));
            }
            return;
        }
        if let Some(k) = single_key(v, SRC_REF) {
            self.note(k);
            return;
        }
        match v {
            Value::Array(xs) => xs.iter().for_each(|x| self.note_value(x, logs, skips)),
            Value::Object(m) => m.values().for_each(|x| self.note_value(x, logs, skips)),
            _ => {}
        }
    }

    /// The references of a dropped branch, in order: those of the events
    /// of a block noted before are noted already.
    pub(super) fn note_pruned(&mut self, p: &Pruned) {
        match p.app {
            Some(app) => {
                self.note(app.src);
                for event in p.log.iter().skip(app.base) {
                    self.note_event(event);
                }
            }
            None => {
                let mut seen = std::mem::take(&mut self.seen);
                for event in p.log.unseen_in_order(&mut seen) {
                    self.note_event(event);
                }
                self.seen = seen;
            }
        }
    }
}

/// A reference to a source as JSON text (`source_ref` written out).
const SRC_REF_TEXT: &str = "{\"$src\":";

/// The references to sources in JSON text, in order.
pub(super) fn src_refs(text: &str) -> Vec<usize> {
    let mut refs = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find(SRC_REF_TEXT) {
        let after = &rest[at + SRC_REF_TEXT.len()..];
        let end = after.find('}').unwrap_or(after.len());
        if let Ok(k) = after[..end].parse() {
            refs.push(k);
        }
        rest = &after[end..];
    }
    refs
}

/// Where the file's text goes: a `String`, or a writer (the file itself,
/// so that a large certificate is not held in memory as a whole).
pub(super) trait TextOut {
    fn push_str(&mut self, s: &str);
    fn push(&mut self, c: char) {
        self.push_str(c.encode_utf8(&mut [0; 4]));
    }
}

impl TextOut for String {
    fn push_str(&mut self, s: &str) {
        String::push_str(self, s);
    }
    fn push(&mut self, c: char) {
        String::push(self, c);
    }
}

/// A writer as [`TextOut`]: the first error is kept, and nothing is
/// written after it.
struct WriteOut<'a> {
    w: &'a mut dyn std::io::Write,
    err: Option<std::io::Error>,
}

impl TextOut for WriteOut<'_> {
    fn push_str(&mut self, s: &str) {
        if self.err.is_none()
            && let Err(e) = self.w.write_all(s.as_bytes())
        {
            self.err = Some(e);
        }
    }
}

/// The number in the file of the source `k` of the session's table: the
/// writer notes every source that the text it writes refers to before it
/// writes it ([`Numbering`]).
fn file_number(k: Option<usize>, ids: &BTreeMap<usize, usize>) -> usize {
    *k.and_then(|k| ids.get(&k))
        .expect("a reference to a source that the file numbers")
}

/// Copy JSON text, with each reference to a source replaced by the source's
/// number in the file.
pub(super) fn write_text(text: &str, ids: &BTreeMap<usize, usize>, out: &mut impl TextOut) {
    let mut rest = text;
    while let Some(at) = rest.find(SRC_REF_TEXT) {
        out.push_str(&rest[..at]);
        let after = &rest[at + SRC_REF_TEXT.len()..];
        let end = after.find('}').unwrap_or(after.len());
        out.push_str(&file_number(after[..end].parse().ok(), ids).to_string());
        rest = after.get(end + 1..).unwrap_or_default();
    }
    out.push_str(rest);
}

/// `v` as JSON text, with the logs of the export in place of their
/// references and the numbers of the sources in the file in place of
/// theirs.
pub(super) fn write_expanded(
    v: &Value,
    log_ids: &[usize],
    ids: &BTreeMap<usize, usize>,
    out: &mut impl TextOut,
) {
    if let Some(k) = log_ref(v).and_then(|k| log_ids.get(k)) {
        out.push_str(&k.to_string());
        return;
    }
    if let Some(k) = single_key(v, SRC_REF) {
        out.push_str(&file_number(Some(k), ids).to_string());
        return;
    }
    match v {
        Value::Array(xs) => {
            out.push('[');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expanded(x, log_ids, ids, out);
            }
            out.push(']');
        }
        Value::Object(m) => {
            out.push('{');
            for (i, (k, x)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&Value::String(k.clone()).to_string());
                out.push(':');
                write_expanded(x, log_ids, ids, out);
            }
            out.push('}');
        }
        scalar => write_text(&scalar.to_string(), ids, out),
    }
}

/// Tables local to one proof or source. The numbers reflect first use,
/// never hash iteration order. Borrow the values from the recorded events,
/// including large unifier families shared by several split arms.
#[derive(Default)]
struct FieldTable<'a>(FastMap<&'a str, usize>);

impl<'a> FieldTable<'a> {
    /// The number of the value with the JSON text `text`.
    fn index(&mut self, text: &'a str) -> usize {
        let k = self.0.len();
        *self.0.entry(text).or_insert(k)
    }

    fn write(self, out: &mut impl TextOut) {
        let mut ordered = vec![""; self.0.len()];
        for (text, i) in self.0 {
            ordered[i] = text;
        }
        out.push('[');
        for (i, text) in ordered.iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            out.push_str(text);
        }
        out.push(']');
    }
}

#[derive(Default)]
struct LogFields<'a> {
    vars: FieldTable<'a>,
    unifiers: FieldTable<'a>,
}

impl<'a> LogFields<'a> {
    /// Number fields in table order, then write the event in text order.
    /// Each edit covers a whole JSON value, so source references in the
    /// surrounding text (including nested applications) stay intact.
    fn write_event(
        &mut self,
        e: &'a EventText,
        ids: &BTreeMap<usize, usize>,
        out: &mut impl TextOut,
    ) {
        let mut edits: Vec<_> = e
            .pack()
            .iter()
            .map(|edit| {
                let field = &e.text[edit.start as usize..edit.end as usize];
                let id = match edit.kind {
                    PackKind::Zero => 0,
                    PackKind::Var => self.vars.index(field),
                    PackKind::Unifiers => self.unifiers.index(field),
                };
                (edit, id)
            })
            .collect();
        edits.sort_unstable_by_key(|(edit, _)| edit.start);
        let mut at = 0;
        for (edit, id) in edits {
            write_text(&e.text[at..edit.start as usize], ids, out);
            out.push_str(&id.to_string());
            at = edit.end as usize;
        }
        write_text(&e.text[at..], ids, out);
    }
}

/// The logs of one certificate file or one source record, as a tree: a log
/// that continues an earlier one names it (`base`), the place in it where
/// it starts (`from`) and how many of its events it shares (`n`), and
/// lists only the events after those (`ev`).
#[derive(Default)]
pub(super) struct LogTable {
    /// Each log's events, those it shares included.
    seqs: Vec<Vec<Event>>,
    /// Each log's `(base, from, n)`, if it shares events.
    heads: Vec<Option<(usize, usize, usize)>>,
    /// The first place of each event (by its address) in the logs.
    at: FastMap<usize, (usize, usize)>,
    /// The logs by their identity and the number of events they skip.
    by_id: BTreeMap<((usize, Vec<usize>), usize), usize>,
}

fn event_addr(e: &Event) -> usize {
    Arc::as_ptr(e) as *const u8 as usize
}

impl LogTable {
    /// The number of the log `events` without its first `skip`.
    pub(super) fn add(&mut self, events: &Events, skip: usize) -> usize {
        let key = (events.identity(), skip);
        if let Some(&k) = self.by_id.get(&key) {
            return k;
        }
        let seq: Vec<Event> = events.iter().skip(skip).cloned().collect();
        let k = self.seqs.len();
        let head = self.longest_shared(&seq);
        let shared = head.map_or(0, |(_, _, n)| n);
        for (i, e) in seq.iter().enumerate().skip(shared) {
            self.at.entry(event_addr(e)).or_insert((k, i));
        }
        self.seqs.push(seq);
        self.heads.push(head);
        self.by_id.insert(key, k);
        k
    }

    /// The range `(base, from, n)` of an earlier log that `seq` starts with,
    /// as long as there is one.  The log where the first event is first
    /// written can share only the beginning: two branches that part after
    /// a branch that parted from it share more with that branch, which
    /// holds the next event.  So when the shared events end, the range
    /// moves to the log where the next event is first written, if the
    /// events before it there are the same.
    fn longest_shared(&self, seq: &[Event]) -> Option<(usize, usize, usize)> {
        let &(mut b, mut from) = self.at.get(&event_addr(seq.first()?))?;
        let mut n = 0;
        loop {
            n += seq[n..]
                .iter()
                .zip(&self.seqs[b][from + n..])
                .take_while(|(x, y)| Arc::ptr_eq(x, y))
                .count();
            let Some(&(b2, i2)) = seq.get(n).and_then(|e| self.at.get(&event_addr(e))) else {
                break;
            };
            if i2 < n
                || !seq[..n]
                    .iter()
                    .zip(&self.seqs[b2][i2 - n..i2])
                    .all(|(x, y)| Arc::ptr_eq(x, y))
            {
                break;
            }
            (b, from) = (b2, i2 - n);
        }
        Some((b, from, n))
    }

    /// Lean checks omitted premise candidates for unifiability. Only omit a
    /// direct failed connection when a retained sibling records this exact
    /// goal. Keep the first branch even if none of the candidates survive.
    pub(super) fn implicit_premise(&self, p: &Pruned) -> bool {
        if p.app.is_some() || p.why != "eqStore" || !p.extra.is_empty() {
            return false;
        }
        let mut rev = p.log.iter().rev();
        let mut next = || rev.next().map(event_value);
        let ends_as_candidate = next().is_some_and(|dead| {
            matches!(ChainStage::Edge.advance(&dead), Some(ChainStage::NoUnifier))
        }) && next().is_some_and(|edge| {
            matches!(
                ChainStage::Connecting.advance(&edge),
                Some(ChainStage::Edge)
            )
        }) && next().is_some_and(|v| v["ev"] == "premCase");
        if !ends_as_candidate {
            return false;
        }
        while let Some(e) = rev.next() {
            let ev = event_value(e);
            match ev["ev"].as_str() {
                Some("exploitFr" | "exploitIn" | "exploitKU" | "requiresKU" | "less") => (),
                Some("eqSimp") if ev["rule"] == "tautology" => (),
                // a node of a rule without variants, or with one variant
                // that is the rule itself
                Some("node") if e.rule_without_variants() || ev["variantSubsts"] == json!([[]]) => {
                    let Some(goal) = rev.next() else { return false };
                    let Some(&(b, i)) = self.at.get(&event_addr(goal)) else {
                        return false;
                    };
                    let goal_ev = event_value(goal);
                    return goal_ev["ev"] == "solveGoal"
                        && goal_ev["goal"]["ev"] == "premise"
                        && rev
                            .map(event_addr)
                            .eq(self.seqs[b][..i].iter().rev().map(event_addr));
                }
                _ => return false,
            }
        }
        false
    }

    /// The references to sources in the events of the logs, in order.
    fn note_sources(&self, numbering: &mut Numbering) {
        for (seq, head) in self.seqs.iter().zip(&self.heads) {
            let shared = head.map_or(0, |(_, _, n)| n);
            seq[shared..].iter().for_each(|e| numbering.note_event(e));
        }
    }

    /// Both lemma proofs and precomputed sources use this representation.
    /// Keep occurrences distinct when finding log prefixes. Once the
    /// prefixes are fixed, equal event text can share a dictionary entry.
    pub(super) fn write(&self, ids: &BTreeMap<usize, usize>, out: &mut impl TextOut) {
        let mut index = tamarin_utils::FastMap::<&str, usize>::default();
        let mut events = Vec::new();
        out.push_str(r#"{"entries":["#);
        for (k, (seq, head)) in self.seqs.iter().zip(&self.heads).enumerate() {
            if k != 0 {
                out.push(',');
            }
            out.push('{');
            let shared = match head {
                Some((b, from, n)) => {
                    out.push_str(&format!(r#""base":{b},"from":{from},"n":{n},"#));
                    *n
                }
                None => 0,
            };
            out.push_str(r#""ev":["#);
            for (i, e) in seq[shared..].iter().enumerate() {
                if i != 0 {
                    out.push(',');
                }
                let id = index.entry(e).or_insert_with(|| {
                    events.push(e);
                    events.len() - 1
                });
                out.push_str(&id.to_string());
            }
            out.push_str("]}");
        }
        drop(index);
        let mut fields = LogFields::default();
        out.push_str(r#"],"events":["#);
        for (i, text) in events.into_iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            fields.write_event(text, ids, out);
        }
        out.push_str(r#"],"vars":"#);
        fields.vars.write(out);
        out.push_str(r#","unifiers":"#);
        fields.unifiers.write(out);
        out.push('}');
    }
}

/// A dropped branch, with its log in `table`: one of an application of a
/// source case (`app`) holds the events after the case's log, and names the
/// source (a reference) and the case; one of the precomputation of a
/// source (`own`) is of phase `precompute`.
pub(super) fn pruned_entry(p: &Pruned, own: bool, table: &mut LogTable) -> Value {
    let mut head = pruned_head(p);
    let skip = match (p.app, own) {
        (Some(app), _) => {
            set_applied(&mut head, source_ref(app.src), app.case.into());
            app.base
        }
        (None, true) => {
            head["phase"] = "precompute".into();
            0
        }
        (None, false) => 0,
    };
    head["log"] = table.add(&p.log, skip).into();
    head
}

/// The entry of a dropped branch without its log: `why` and the further
/// fields.
pub(super) fn pruned_head(p: &Pruned) -> Value {
    let mut head = object([("why", p.why.as_str().into())]);
    for (k, v) in &p.extra {
        head[*k] = v.as_ref().clone();
    }
    head
}

/// The fields of the entry of a branch dropped in an application of case
/// `case` of source `src`.
pub(super) fn set_applied(entry: &mut Value, src: Value, case: Value) {
    entry["srcId"] = src;
    entry["caseId"] = case;
    entry["phase"] = "apply".into();
}

/// The record of source `k` of the session's table in the theory file:
/// `{"goal", "refined", "refs", "logs", "cases", "pruned"}`, with the
/// digests of the sources it refers to (`refs`, a reference is an index
/// into it).
fn source_record(lean: bool, entry: &SourceEntry, digest_of: &dyn Fn(usize) -> String) -> String {
    let mut table = LogTable::default();
    let cases: Vec<usize> = entry.cases.iter().map(|l| table.add(l, 0)).collect();
    let mut seen = tamarin_utils::FastSet::default();
    let mut pruned = Vec::new();
    let mut numbering = Numbering::default();
    // in the order of the passes, each entry once (an application's list of
    // cases that do not fit can be recorded in several passes)
    for part in Derivation::parts(&entry.derivation) {
        for p in &part.pruned {
            if lean && table.implicit_premise(p) {
                continue;
            }
            let e = pruned_entry(p, true, &mut table);
            let text: Arc<str> = Arc::from(e.to_string());
            if seen.insert(text.clone()) {
                numbering.note_text(&text);
                pruned.push(text);
            }
        }
        part.used.iter().for_each(|&k| numbering.note(k));
    }
    // No more logs can be added. Release the construction indices
    // before allocating the full record.
    drop(seen);
    drop(std::mem::take(&mut table.at));
    drop(std::mem::take(&mut table.by_id));
    table.note_sources(&mut numbering);
    let ids = &numbering.ids;
    let refs: Vec<String> = numbering.order.iter().map(|&k| digest_of(k)).collect();
    let head = json!({"goal": entry.goal, "refined": entry.refined, "refs": refs}).to_string();
    let mut out = String::new();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"logs\":");
    table.write(ids, &mut out);
    out.push_str(",\"cases\":[");
    for (c, k) in cases.iter().enumerate() {
        if c > 0 {
            out.push(',');
        }
        out.push_str(&format!("{{\"log\":{k}}}"));
    }
    out.push_str("],\"pruned\":[");
    for (i, text) in pruned.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_text(text, ids, &mut out);
    }
    out.push_str("]}");
    out
}

/// A record of the theory file: `{"digest": "sha256:<hex>", "<key>": text}`,
/// the digest that of `text` exactly as written.
pub(super) fn theory_record(key: &str, mut text: String) -> (String, String) {
    use sha2::{Digest, Sha256};
    let digest = format!("sha256:{:x}", Sha256::digest(text.as_bytes()));
    text.insert_str(0, &format!("{{\"digest\":\"{digest}\",\"{key}\":"));
    text.push('}');
    (digest, text)
}

/// Encode the immutable rule classes once for all lemmas in this replay
/// session. Publication still checks which records the destination has.
pub(super) fn rules_record(
    ctx: &crate::constraint::solver::context::ProofContext,
) -> Arc<(String, String)> {
    let build = || {
        let class = |rules: &[crate::constraint::solver::context::RuleWithConstrs]| -> Value {
            rules.iter().map(|(r, _)| rule(r)).collect()
        };
        let rules = &ctx.classified_rules;
        let record = object([
            ("protocol", class(&rules.protocol)),
            ("construct", class(&rules.construct)),
            ("destruct", class(&rules.destruct)),
        ]);
        Arc::new(theory_record("rules", encode(&record)))
    };
    match &ctx.cert {
        Some(session) => session.rules.get_or_init(build).clone(),
        None => build(),
    }
}

/// The digest of the record of source `k` (computed once per session), and
/// the records of it and of the sources it refers to that the theory file
/// does not have (by the digests of its records, `have`) and `new` does
/// not have yet (`done`: the digests of the sources handled so far).
#[allow(clippy::too_many_arguments)]
fn source_digest(
    lean: bool,
    done: &mut BTreeMap<usize, String>,
    entries: &[Arc<SourceEntry>],
    k: usize,
    stack: &mut Vec<usize>,
    have: &std::collections::BTreeSet<String>,
    new: &mut Vec<(String, String)>,
) -> Result<String, String> {
    if let Some(d) = done.get(&k) {
        return Ok(d.clone());
    }
    if stack.contains(&k) {
        return Err(format!("certificate: source {k} refers to itself"));
    }
    let entry = entries
        .get(k)
        .ok_or_else(|| format!("certificate: source {k} is not in the session's table"))?;
    // (a record is written after those it refers to)
    if let Some(d) = entry.digest.get()
        && have.contains(d)
    {
        done.insert(k, d.clone());
        return Ok(d.clone());
    }
    stack.push(k);
    // the digests of the sources it refers to, first
    let mut refs = BTreeMap::new();
    for &r in entry.refs() {
        refs.insert(r, source_digest(lean, done, entries, r, stack, have, new)?);
    }
    stack.pop();
    // (the record refers to sources of `refs` only: those of its logs and
    // of its dropped branches, and those its derivation applied)
    let text = source_record(lean, entry, &|r| {
        refs.get(&r)
            .cloned()
            .expect("a source that a source record refers to has a digest")
    });
    let (digest, line) = theory_record("source", text);
    debug_assert!(entry.digest.get().is_none_or(|d| *d == digest));
    let _ = entry.digest.set(digest.clone());
    done.insert(k, digest.clone());
    new.push((digest.clone(), line));
    Ok(digest)
}

/// The file for a lemma whose proof could not be exported.
pub fn error_certificate(theory: &str, lemma: &str, error: &str) -> String {
    let mut head = header(theory, lemma);
    head["error"] = error.into();
    head.to_string()
}

/// The fields that every certificate file has.
fn header(theory: &str, lemma: &str) -> Value {
    object([
        ("version", CERT_FORMAT_VERSION.into()),
        ("theory", theory.into()),
        ("lemma", lemma.into()),
    ])
}

/// Whether a reason for being outside the fragment is a contradiction that
/// the checker does not have (`contradiction <kind>`, the `unsupported` of a
/// leaf of the proof tree or of a branch dropped while precomputing a
/// source): the log of such a proof is complete, and only the branches that
/// the contradiction closes have no counterpart in the checker.
fn is_contradiction_reason(reason: &str) -> bool {
    reason.starts_with("contradiction ")
}

/// Whether `--cert-force` writes the proof of a certificate with this
/// reason: a contradiction the checker does not have, or a `last` atom of
/// the lemma, a restriction or a reused lemma (the log is complete; the
/// checker has no `last` outside the induction hypothesis).
pub(super) fn is_forceable_reason(reason: &str) -> bool {
    is_contradiction_reason(reason) || reason == USER_LAST_REASON
}

/// The reason of a `last` atom in the lemma's initial system.
pub(super) const USER_LAST_REASON: &str = "last atom";

/// The certificate file for a lemma: the proof tree with the sources it
/// refers to, or the reason why the proof is outside the checker's fragment.
/// With `force` (`--cert-force`), a proof that is outside only by
/// contradictions the checker does not have or by a `last` atom of its
/// initial system (see `is_forceable_reason`) still gets its proof tree,
/// with `fragment: false`, the reasons, and `forced: true`.
#[cfg(test)]
pub(super) fn certificate(
    theory: &str,
    lemma: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
) -> Result<String, String> {
    let mut out = String::new();
    certificate_into(theory, lemma, tree, session, force, None, &mut out)?
        .map_err(|e| e.to_string())?;
    Ok(out)
}

/// The certificate file for a lemma (see `certificate`), written to `w` as
/// it is made (a large certificate is not held in memory as a whole).
/// `Err` if there is no certificate; then nothing has been written.  `Ok(Err(e))` if
/// writing failed. A successful proof returns its header and root method.
/// A diagnostic returns the reasons for being outside the fragment.
pub fn write_certificate(
    theory: &str,
    lemma: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
    dir: &std::path::Path,
    w: &mut dyn std::io::Write,
) -> Result<std::io::Result<Value>, String> {
    let mut out = WriteOut { w, err: None };
    let stored = certificate_into(theory, lemma, tree, session, force, Some(dir), &mut out)?;
    Ok(out.err.map_or(stored, Err))
}

/// The name of the theory file of the certificates of `theory` (in the
/// directory of the certificates).
pub(crate) fn theory_file_name(theory: &str) -> String {
    format!("{theory}.theory.jsonl")
}

/// Emit the referenced theory records first when writing to a directory.
/// A replay error leaves the lemma output untouched.
#[allow(clippy::too_many_arguments)]
fn certificate_into(
    theory: &str,
    lemma: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
    dir: Option<&std::path::Path>,
    out: &mut impl TextOut,
) -> Result<std::io::Result<Value>, String> {
    let outside = |reasons: std::collections::BTreeSet<String>| {
        let mut head = header(theory, lemma);
        head["fragment"] = false.into();
        head["reasons"] = reasons.into_iter().collect();
        head
    };
    let mut ex = match tree {
        Err(ExportError::Replay(msg)) => return Err(format!("certificate replay failed: {msg}")),
        Err(ExportError::Prove(e)) => return Err(format!("certificate replay failed: {e:?}")),
        Ok(ex) => ex,
    };
    let entries = session.entries();
    // The logs of the file, as a tree; the sources the file refers to: those
    // of the proof (its `source` events, the sources it applies without a
    // case, the cases that do not fit).
    let mut table = LogTable::default();
    let log_ids: Vec<usize> = ex
        .logs
        .iter()
        .zip(&ex.skips)
        .map(|(log, &skip)| table.add(log, skip))
        .collect();
    let unfit: Vec<Value> = ex
        .unfit
        .iter()
        .map(|p| pruned_entry(p, false, &mut table))
        .collect();
    let mut numbering = Numbering::default();
    numbering.note_value(&ex.proof, &[], &[]);
    unfit.iter().for_each(|e| numbering.note_value(e, &[], &[]));
    table.note_sources(&mut numbering);
    ex.used.iter().for_each(|&k| numbering.note(k));
    // and those that these refer to, for the reasons
    let mut closure = numbering.order.clone();
    let mut next = 0;
    while let Some(&k) = closure.get(next) {
        next += 1;
        let Some(entry) = entries.get(k) else {
            return Err(format!(
                "certificate: source {k} is not in the session's table"
            ));
        };
        for &r in entry.refs() {
            if !closure.contains(&r) {
                closure.push(r);
            }
        }
    }

    let mut scan = Outside {
        logs: &ex.logs,
        seen: vec![false; ex.logs.len()],
        blocks: SeenBlocks::default(),
        reasons: std::collections::BTreeSet::new(),
    };
    collect_outside(&ex.proof, &mut scan);
    if ex.user_last {
        scan.reasons.insert(USER_LAST_REASON.to_string());
    }
    ex.unfit
        .iter()
        .for_each(|p| collect_outside_pruned(p, &mut scan));
    for &k in &closure {
        scan.reasons.extend(entries[k].reasons().iter().cloned());
    }
    let forced =
        force && !scan.reasons.is_empty() && scan.reasons.iter().all(|r| is_forceable_reason(r));
    if !scan.reasons.is_empty() && !forced {
        let diagnostic = outside(scan.reasons);
        out.push_str(&diagnostic.to_string());
        return Ok(Ok(diagnostic));
    }
    let theory_file = theory_file_name(theory);
    let (rules_digest, rules_line) = ex.rules.as_ref();
    let mut digests = Vec::with_capacity(numbering.order.len());
    {
        // Only source serialization and publication are shared. No proof
        // search, replay or writes to the lemma writer occur under this lock.
        // An error forgets what is known of the file.
        let path = dir.map(|d| d.join(&theory_file));
        let mut published = session.published.lock().unwrap_or_else(|e| e.into_inner());
        // the records of the rules and the sources that the file lacks
        let mut records = |have: &std::collections::BTreeSet<String>| {
            let mut new = Vec::new();
            if !have.contains(rules_digest) {
                new.push((rules_digest.clone(), rules_line.clone()));
            }
            let mut done = BTreeMap::new();
            digests.clear();
            for &k in &numbering.order {
                digests.push(source_digest(
                    session.lean,
                    &mut done,
                    &entries,
                    k,
                    &mut Vec::new(),
                    have,
                    &mut new,
                )?);
            }
            Ok::<_, String>(new)
        };
        match path {
            None => {
                records(&Default::default())?;
            }
            Some(path) => {
                let known = if published.current(&path) {
                    Some(records(&published.have)?)
                } else {
                    None
                };
                if known.as_ref().is_none_or(|new| !new.is_empty()) {
                    let stored = published.store(&path, theory, |have| match known {
                        Some(new) => Ok(new),
                        None => records(have),
                    });
                    match stored {
                        Ok(Ok(())) => {}
                        Ok(Err(e)) => {
                            *published = PublishedTheory::default();
                            return Err(e);
                        }
                        Err(e) => {
                            *published = PublishedTheory::default();
                            return Ok(Err(e));
                        }
                    }
                }
            }
        }
    }
    let ids = &numbering.ids;
    let texts: Vec<String> = unfit
        .iter()
        .map(|e| {
            let mut text = String::new();
            write_text(&e.to_string(), ids, &mut text);
            text
        })
        .collect();
    // in a fixed order and without repetitions
    let mut other: Vec<&str> = texts.iter().map(String::as_str).collect();
    other.sort_unstable();
    other.dedup();
    let places: Vec<_> = texts
        .iter()
        .map(|text| {
            other
                .binary_search(&text.as_str())
                .expect("entry in prunedOther")
        })
        .collect();
    resolve_unfit(&mut ex.proof, &places);
    let mut head = if forced {
        let mut head = outside(scan.reasons);
        head["forced"] = true.into();
        head
    } else {
        header(theory, lemma)
    };
    // A small report for the driver. The root method selects the Lean
    // checker. The proof and its source references stay in the file.
    head["theoryFile"] = theory_file.into();
    let mut summary = head.clone();
    summary["proof"] = json!({"method": ex.proof.get("method")});
    // the restrictions of a proof by induction (see "Induction")
    if ex.proof.get("method").and_then(Value::as_str) == Some("induction")
        && !ex.restrictions.is_null()
    {
        head["restrictions"] = std::mem::take(&mut ex.restrictions);
    }
    head["rules"] = rules_digest.as_str().into();
    head["sources"] = digests.into();
    let head = head.to_string();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"logs\":");
    table.write(ids, out);
    out.push_str(",\"proof\":");
    write_expanded(&ex.proof, &log_ids, ids, out);
    out.push_str(",\"prunedOther\":[");
    for (i, o) in other.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(o);
    }
    out.push_str("]}");
    Ok(Ok(summary))
}
