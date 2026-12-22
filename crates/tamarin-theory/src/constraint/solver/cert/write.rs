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

/// A session source reference is an object with just the `$src` field.
fn source_index(v: &Value) -> Option<usize> {
    let m = v.as_object()?;
    if m.len() != 1 {
        return None;
    }
    m.get(SRC_REF)?.as_u64().map(|k| k as usize)
}

impl Numbering {
    pub(super) fn note(&mut self, src: usize) {
        if let std::collections::btree_map::Entry::Vacant(slot) = self.ids.entry(src) {
            slot.insert(self.order.len());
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

    /// Proofs and pruned entries belong to one file. Replace source
    /// references in place as we assign numbers, so the JSON serializer
    /// can stream the proof directly. Shared log text is numbered separately.
    pub(super) fn number_sources(&mut self, v: &mut Value) {
        if let Some(k) = source_index(v) {
            self.note(k);
            *v = self.ids[&k].into();
            return;
        }
        match v {
            Value::Array(xs) => xs.iter_mut().for_each(|x| self.number_sources(x)),
            Value::Object(m) => m.values_mut().for_each(|x| self.number_sources(x)),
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
    fn push_json(&mut self, v: &Value) {
        self.push_str(&encode(v));
    }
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
    fn push_json(&mut self, v: &Value) {
        if self.err.is_none()
            && let Err(e) = serde_json::to_writer(&mut self.w, v)
        {
            self.err = Some(e.into());
        }
    }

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
    clauses: FieldTable<'a>,
    repeated: FastMap<&'a str, bool>,
    mapping_runs: Runs,
    source_fields: FastMap<(SourceField, &'a str), usize>,
}

impl<'a> LogFields<'a> {
    /// Share a clause or a nested variable only if repeated across the
    /// unique events or already present in a typed field.
    fn note_fields(&mut self, e: &'a EventText) {
        for edit in e.pack() {
            if matches!(
                edit.kind,
                PackKind::Var
                    | PackKind::Identity
                    | PackKind::MapFrom
                    | PackKind::MapTo
                    | PackKind::NestedVar { .. }
                    | PackKind::Clause
            ) {
                let field = edit.field(e);
                self.repeated
                    .entry(field)
                    .and_modify(|x| *x = true)
                    .or_insert(false);
            }
        }
    }

    /// Number fields in table order, then write the event in text order.
    /// Each edit covers a whole JSON value, so source references in the
    /// surrounding text (including nested applications) stay intact.
    fn write_event(
        &mut self,
        e: &'a EventText,
        row: usize,
        ids: &BTreeMap<usize, usize>,
        out: &mut impl TextOut,
    ) {
        if e.direct_fresh() {
            // pack_marks always lists the supplier, consumer and witness in that order.
            out.push_str(r#"["fresh""#);
            for edit in e.pack() {
                out.push(',');
                out.push_str(&self.vars.index(edit.field(e)).to_string());
            }
            out.push(']');
            return;
        }
        let mut edits: Vec<_> = e
            .pack()
            .iter()
            .filter_map(|edit| {
                let field = edit.field(e);
                let mut edit = *edit;
                let id = match edit.kind {
                    PackKind::NestedVar { .. } | PackKind::Clause if !self.repeated[field] => {
                        return None;
                    }
                    PackKind::Shared(key) => {
                        if field == "[]" {
                            return None;
                        }
                        let first = *self.source_fields.entry((key, field)).or_insert(row);
                        if first == row {
                            return None;
                        }
                        first
                    }
                    PackKind::Zero | PackKind::SameAsFrom | PackKind::Mapping => 0,
                    PackKind::Clause => self.clauses.index(field),
                    PackKind::NestedVar { .. } | PackKind::Var => self.vars.index(field),
                    // Flatten [x,x] to 2*x and [x,y] to 2*x+1,y. The two edits
                    // for a nonidentity mapping also consume its brackets.
                    PackKind::Identity => 2 * self.vars.index(field),
                    PackKind::MapFrom => {
                        edit.start -= 1;
                        2 * self.vars.index(field) + 1
                    }
                    PackKind::MapTo => {
                        edit.end += 1;
                        self.vars.index(field)
                    }
                    PackKind::Unifiers => self.unifiers.index(field),
                };
                Some((edit, id))
            })
            .collect();
        edits.sort_unstable_by_key(|(edit, _)| edit.start);
        // Wrap only events that need recursive expansion. All field
        // references in nested source applications share this outer table.
        let nested = edits
            .iter()
            .any(|(e, _)| matches!(e.kind, PackKind::NestedVar { .. }));
        if nested {
            out.push('[');
        }
        // Most events have no source references. The recorder already
        // indexed them, so only scan the intervening text when needed.
        let copy = |text: &str, out: &mut _| {
            if e.srcs().is_empty() {
                TextOut::push_str(out, text);
            } else {
                write_text(text, ids, out);
            }
        };
        let mut at = 0;
        for (pos, &(edit, id)) in edits.iter().enumerate() {
            // A shared field or mapping consumes all its inner edits.
            if (edit.start as usize) < at {
                continue;
            }
            copy(&e.text[at..edit.start as usize], out);
            match edit.kind {
                PackKind::Mapping => {
                    // The inner edits are the flattened indices in serialization order.
                    let items = edits[pos + 1..]
                        .iter()
                        .take_while(|(e, _)| e.start < edit.end)
                        .map(|(_, id)| *id)
                        .collect::<Vec<_>>();
                    self.mapping_runs.write(row, &items, out);
                }
                PackKind::NestedVar { tagged: true } => out.push_str(&format!(r#"{{"$v":{id}}}"#)),
                _ => out.push_str(&id.to_string()),
            }
            at = edit.end as usize;
        }
        copy(&e.text[at..], out);
        if nested {
            out.push(']');
        }
    }
}

/// Reuse runs of indices even when two sequences differ at both ends.
/// A range names literal indices in an earlier encoded row. Eight
/// indices amortize the three numbers and brackets of the reference.
const RUN: usize = 8;

#[derive(Default)]
struct Runs(FastMap<[usize; RUN], (usize, usize)>);

impl Runs {
    fn write(&mut self, row: usize, indices: &[usize], out: &mut impl TextOut) {
        out.push('[');
        let mut offset = 0;
        for chunk in indices.chunks(RUN) {
            if offset != 0 {
                out.push(',');
            }
            if let Ok(key) = <[usize; RUN]>::try_from(chunk) {
                let (base, start) = *self.0.entry(key).or_insert((row, offset));
                if base < row {
                    out.push_str(&format!("[{base},{start},{RUN}]"));
                    offset += 1;
                    continue;
                }
            }
            for (i, id) in chunk.iter().enumerate() {
                if i != 0 {
                    out.push(',');
                }
                out.push_str(&id.to_string());
            }
            offset += chunk.len();
        }
        out.push(']');
    }
}

/// A row inherits the first `shared` events of `base` (unused for an
/// empty prefix). Only the remaining events need storage.
#[derive(Debug, Default)]
struct LogRow {
    base: usize,
    shared: usize,
    suffix: Vec<Event>,
}

/// The logs of one certificate file or one source record.
#[derive(Debug, Default)]
pub(super) struct LogTable {
    rows: Vec<LogRow>,
    /// A prefix is identified by the first row containing it and its
    /// length, with (0, 0) for the empty prefix. Extending it by one
    /// event occurrence gives the first row containing that longer prefix.
    prefixes: FastMap<(usize, usize, usize), usize>,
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
        let k = self.rows.len();
        let mut row = LogRow::default();
        let mut base = 0;
        for (i, e) in events.iter().skip(skip).enumerate() {
            base = *self.prefixes.entry((base, i, event_addr(e))).or_insert(k);
            if base == k {
                row.suffix.push(e.clone());
            } else {
                row.base = base;
                row.shared = i + 1;
            }
        }
        self.rows.push(row);
        self.by_id.insert(key, k);
        k
    }

    fn has_prefix<'a>(&self, events: impl Iterator<Item = &'a Event>) -> bool {
        let mut base = 0;
        for (i, e) in events.enumerate() {
            let Some(&next) = self.prefixes.get(&(base, i, event_addr(e))) else {
                return false;
            };
            base = next;
        }
        true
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
                    let goal_ev = event_value(goal);
                    return goal_ev["ev"] == "solveGoal"
                        && goal_ev["goal"]["ev"] == "premise"
                        && self.has_prefix(rev.rev().chain(std::iter::once(goal)));
                }
                _ => return false,
            }
        }
        false
    }

    /// Once all logs have numbers, release both lookup maps before
    /// writing the record and number the sources in event order.
    fn finish_indexing(&mut self, numbering: &mut Numbering) {
        self.prefixes = FastMap::default();
        self.by_id.clear();
        for row in &self.rows {
            row.suffix.iter().for_each(|e| numbering.note_event(e));
        }
    }

    /// Both lemma proofs and precomputed sources use this representation.
    /// Keep occurrences distinct when finding log prefixes. Once the
    /// prefixes are fixed, equal event text can share a dictionary entry.
    pub(super) fn write(&self, ids: &BTreeMap<usize, usize>, out: &mut impl TextOut) {
        let mut index = tamarin_utils::FastMap::<&str, usize>::default();
        let mut events = Vec::new();
        // Sharing an index list saves space only if the reference is shorter.
        // Each index costs at least one digit and one separator.
        let ref_width = self.rows.len().to_string().len();
        let mut suffixes = FastMap::<Vec<usize>, usize>::default();
        let mut suffix = Vec::new();
        let mut runs = Runs::default();
        out.push_str(r#"{"entries":["#);
        for (k, row) in self.rows.iter().enumerate() {
            if k != 0 {
                out.push(',');
            }
            out.push('{');
            if row.shared > 0 {
                out.push_str(&format!(r#""base":{},"n":{},"#, row.base, row.shared));
            }
            // The prefix depends on branch identity. Only the remaining
            // event numbers can be shared across unrelated branches.
            suffix.clear();
            suffix.extend(row.suffix.iter().map(|e| {
                *index.entry(e).or_insert_with(|| {
                    events.push(e);
                    events.len() - 1
                })
            }));
            out.push_str(r#""ev":"#);
            let share = 2 * suffix.len() + 1 > ref_width;
            if share && let Some(first) = suffixes.get(&suffix) {
                out.push_str(&first.to_string());
            } else {
                runs.write(k, &suffix, out);
                if share {
                    suffixes.insert(std::mem::take(&mut suffix), k);
                }
            }
            out.push('}');
        }
        drop(runs);
        drop(suffixes);
        drop(index);
        let mut fields = LogFields::default();
        for e in &events {
            fields.note_fields(e);
        }
        out.push_str(r#"],"events":["#);
        for (i, text) in events.into_iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            fields.write_event(text, i, ids, out);
        }
        out.push_str(r#"],"vars":"#);
        fields.vars.write(out);
        out.push_str(r#","unifiers":"#);
        fields.unifiers.write(out);
        if !fields.clauses.0.is_empty() {
            out.push_str(r#","clauses":"#);
            fields.clauses.write(out);
        }
        out.push('}');
    }
}

/// A dropped source application names its source and case and keeps
/// only the events following the case's log. Other drops keep the full log.
pub(super) fn pruned_entry(p: &Pruned, table: &mut LogTable) -> Value {
    let mut head = pruned_head(p);
    let skip = if let Some(app) = p.app {
        set_applied(&mut head, source_ref(app.src), app.case.into());
        app.base
    } else {
        0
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
}

/// The record of source `k` of the session's table in the theory file:
/// `{"goal", "refined", "refs", "logs", "cases", "pruned"}`, with the
/// digests of the sources it refers to (`refs`, a reference is an index
/// into it).
fn source_record(entry: &SourceEntry, digests: &BTreeMap<usize, Option<&str>>) -> String {
    let mut table = LogTable::default();
    let cases: Vec<usize> = entry.cases.iter().map(|l| table.add(l, 0)).collect();
    let mut seen = tamarin_utils::FastSet::default();
    let mut pruned = Vec::new();
    let mut numbering = Numbering::default();
    // in the order of the passes, each entry once (an application's list of
    // cases that do not fit can be recorded in several passes)
    for part in Derivation::parts(&entry.derivation) {
        for p in &part.pruned {
            if table.implicit_premise(p) {
                continue;
            }
            let e = pruned_entry(p, &mut table);
            let text: Arc<str> = Arc::from(e.to_string());
            if seen.insert(text.clone()) {
                numbering.note_text(&text);
                pruned.push(text);
            }
        }
        part.used.iter().for_each(|&k| numbering.note(k));
    }
    drop(seen);
    table.finish_indexing(&mut numbering);
    let ids = &numbering.ids;
    let refs: Vec<_> = numbering
        .order
        .iter()
        .map(|k| digests[k].expect("source dependencies are written first"))
        .collect();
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

/// Publish source dependencies before the source that refers to them.
/// During this traversal `done` holds None for sources on the current
/// path and borrows completed digests from the session.
fn source_digest<'a>(
    done: &mut BTreeMap<usize, Option<&'a str>>,
    entries: &'a [Arc<SourceEntry>],
    k: usize,
    have: &std::collections::BTreeSet<String>,
    new: &mut Vec<(String, String)>,
) -> Result<&'a str, String> {
    if let Some(digest) = done.get(&k) {
        return digest.ok_or_else(|| format!("certificate: source {k} refers to itself"));
    }
    let entry = entries
        .get(k)
        .ok_or_else(|| format!("certificate: source {k} is not in the session's table"))?;
    let digest = if let Some(d) = entry.digest.get()
        && have.contains(d)
    {
        d
    } else {
        done.insert(k, None);
        for &r in entry.refs() {
            source_digest(done, entries, r, have, new)?;
        }
        let text = source_record(entry, done);
        let (digest, line) = theory_record("source", text);
        let cached = entry.digest.get_or_init(|| digest.clone());
        debug_assert_eq!(cached, &digest);
        new.push((digest, line));
        cached
    };
    done.insert(k, Some(digest));
    Ok(digest)
}

/// The fields that every certificate file has.
fn header(theory: &str, lemma: &str) -> Value {
    object([
        ("version", CERT_FORMAT_VERSION.into()),
        ("theory", theory.into()),
        ("lemma", lemma.into()),
    ])
}

/// The certificate file for a lemma: the proof tree with the sources it
/// refers to, or the reason why the proof is outside the checker's fragment.
/// A proof that is outside only by
/// contradictions the checker does not have or by a `last` atom of its
/// initial system still gets its proof tree,
/// with `fragment: false`, the reasons, and `forced: true`.
#[cfg(test)]
pub(crate) fn certificate(
    theory: &str,
    lemma: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
) -> Result<String, String> {
    let mut out = String::new();
    certificate_into(theory, lemma, tree, session, None, &mut out)?.map_err(|e| e.to_string())?;
    Ok(out)
}

/// Project premise resolutions from the completed proof, including the
/// steps of each precomputed source. Paths guide replay only. Lean must
/// check all producers of a selected premise against the original goal.
fn premise_paths(
    proof: &Value,
    numbering: &Numbering,
    entries: &[Arc<SourceEntry>],
) -> Vec<Vec<String>> {
    use std::collections::BTreeSet;

    fn premise(goal: &Value) -> Option<&str> {
        if goal["ev"] == "premise" {
            goal["fact"]["n"].as_str()
        } else {
            None
        }
    }

    fn solved_premise(event: &Event) -> Option<String> {
        if !event.text.contains("\"solveGoal\"") {
            return None;
        }
        let ev = event_value(event);
        if ev["ev"] != "solveGoal" {
            return None;
        }
        premise(&ev["goal"]).map(str::to_owned)
    }

    // The premises that each case of a source solves, by source entry.
    type Solved = std::collections::BTreeMap<usize, Vec<Vec<String>>>;

    fn visit(
        node: &Value,
        numbering: &Numbering,
        entries: &[Arc<SourceEntry>],
        solved: &mut Solved,
        path: &mut Vec<String>,
        paths: &mut BTreeSet<Vec<String>>,
    ) {
        let depth = path.len();
        if let Some(name) = premise(&node["goal"]) {
            path.push(name.to_owned());
            if let Some(id) = node["srcId"].as_u64() {
                let entry = numbering.order[id as usize];
                let cases = solved.entry(entry).or_insert_with(|| {
                    let cases = entries[entry].cases.iter();
                    cases
                        .map(|case| case.iter().filter_map(solved_premise).collect())
                        .collect()
                });
                for case in cases.iter() {
                    // A raw source starts with the resolution of the
                    // source goal itself, already counted by the caller.
                    let mut tags = case.iter().peekable();
                    tags.next_if(|tag| *tag == name);
                    path.extend(tags.cloned());
                    if path.len() > depth + 1 {
                        paths.insert(path.clone());
                        path.truncate(depth + 1);
                    }
                }
            }
        }
        if let Some(cases) = node["cases"].as_array() {
            if cases.is_empty() && !paths.contains(path.as_slice()) {
                paths.insert(path.clone());
            }
            for case in cases {
                visit(&case["proof"], numbering, entries, solved, path, paths);
            }
        }
        path.truncate(depth);
    }
    let mut paths = BTreeSet::new();
    let mut solved = Solved::new();
    visit(
        proof,
        numbering,
        entries,
        &mut solved,
        &mut Vec::new(),
        &mut paths,
    );
    paths.into_iter().collect()
}

/// Premise paths omit deduction steps and subterm decompositions. Select
/// the full log when the proof uses either operation, even on a trace claim.
fn needs_graph(node: &Value) -> bool {
    let goal = &node["goal"];
    goal["ev"] == "subterm"
        || (goal["ev"] == "action" && matches!(goal["fact"]["n"].as_str(), Some("KU" | "KD")))
        || node["cases"]
            .as_array()
            .is_some_and(|cases| cases.iter().any(|case| needs_graph(&case["proof"])))
}

pub struct NumericEvidence {
    pub paths: Vec<Vec<String>>,
    pub needs_graph: bool,
    /// Replay needs neither a source table nor an induction hypothesis.
    pub source_free: bool,
}

/// Return evidence metadata directly without reinterpreting the JSON header.
pub enum CertificateSummary {
    Proof {
        theory_file: String,
        induction: bool,
        numeric: Option<NumericEvidence>,
    },
    /// Paths for direct replay. An empty path means the branch closed
    /// at the firing that emitted the guard.
    Natural(Vec<Vec<String>>),
    Outside {
        reasons: Value,
    },
}

/// The certificate file for a lemma (see `certificate`), written to `w` as
/// it is made (a large certificate is not held in memory as a whole).
/// `Err` if there is no certificate; then nothing has been written.  `Ok(Err(e))` if
/// writing failed. A proof returns the theory file name and induction flag.
/// Numeric proofs also return premise paths for direct checking when the
/// graph or a graph assumption is outside the supported fragment.
/// A diagnostic returns the reasons for being outside the fragment.
pub fn write_certificate(
    theory: &str,
    lemma: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    dir: &std::path::Path,
    w: &mut dyn std::io::Write,
) -> Result<std::io::Result<CertificateSummary>, String> {
    let mut out = WriteOut { w, err: None };
    let stored = certificate_into(theory, lemma, tree, session, Some(dir), &mut out)?;
    Ok(out.err.map_or(stored, Err))
}

/// The name of the theory file of the certificates of `theory` (in the
/// directory of the certificates).
pub(crate) fn theory_file_name(theory: &str) -> String {
    format!("{theory}.theory.jsonl")
}

/// Emit the referenced theory records first when writing to a directory.
/// A replay error leaves the lemma output untouched.
fn certificate_into(
    theory: &str,
    lemma: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    dir: Option<&std::path::Path>,
    out: &mut impl TextOut,
) -> Result<std::io::Result<CertificateSummary>, String> {
    let outside = |reasons: &std::collections::BTreeSet<FragmentIssue>| {
        let mut head = header(theory, lemma);
        head["fragment"] = false.into();
        head["reasons"] = json!(reasons
            .iter()
            .map(FragmentIssue::text)
            .collect::<std::collections::BTreeSet<_>>());
        head
    };
    let mut ex = match tree {
        Err(ExportError::Replay(msg)) => return Err(format!("certificate replay failed: {msg}")),
        Err(ExportError::Prove(e)) => return Err(format!("certificate replay failed: {e:?}")),
        Ok(ex) => ex,
    };
    let entries = session.entries();
    // Logs of rejected applications follow the proof logs in the same table.
    let ExportLogs {
        mut table,
        retained,
    } = ex.logs;
    let mut unfit: Vec<Value> = ex
        .unfit
        .iter()
        .map(|p| pruned_entry(p, &mut table))
        .collect();
    let mut numbering = Numbering::default();
    numbering.number_sources(&mut ex.proof);
    unfit.iter_mut().for_each(|e| numbering.number_sources(e));
    table.finish_indexing(&mut numbering);
    // and those that these refer to, for the reasons
    let mut closure = numbering.order.clone();
    let mut seen: tamarin_utils::FastSet<_> = closure.iter().copied().collect();
    let mut next = 0;
    while let Some(&k) = closure.get(next) {
        next += 1;
        let Some(entry) = entries.get(k) else {
            return Err(format!(
                "certificate: source {k} is not in the session's table"
            ));
        };
        for &r in entry.refs() {
            if seen.insert(r) {
                closure.push(r);
            }
        }
    }

    let numeric = if let ReplayMode::Numeric { witnesses, graph } = ex.replay {
        let paths = premise_paths(&ex.proof, &numbering, &entries);
        let source_free = numbering.order.is_empty() && ex.proof["method"] != "induction";
        // Source-free trace replay already carries the proof log and
        // can apply previously proved lemmas without a graph assumption.
        let needs_graph = graph || needs_graph(&ex.proof) || (witnesses && !source_free);
        Some(NumericEvidence {
            paths,
            needs_graph,
            source_free,
        })
    } else {
        None
    };
    let mut scan = Outside::default();
    collect_outside(&ex.proof, &mut scan.reasons);
    for log in &retained {
        collect_outside_events(log, &mut scan);
    }
    if ex.user_last {
        scan.reasons.insert(FragmentIssue::LastAtom);
    }
    ex.unfit
        .iter()
        .for_each(|p| collect_outside_pruned(p, &mut scan));
    drop(retained);
    for &k in &closure {
        scan.reasons.extend(entries[k].reasons().iter().cloned());
    }
    let forced = !scan.reasons.is_empty() && scan.reasons.iter().all(FragmentIssue::retains_proof);
    if !scan.reasons.is_empty() && !forced {
        if let Some(evidence) = numeric {
            return Ok(Ok(CertificateSummary::Natural(evidence.paths)));
        }
        let mut diagnostic = outside(&scan.reasons);
        out.push_str(&diagnostic.to_string());
        return Ok(Ok(CertificateSummary::Outside {
            reasons: diagnostic["reasons"].take(),
        }));
    }
    let theory_file = theory_file_name(theory);
    let (rules_digest, rules_line) = ex.rules.as_ref();
    let mut digests = Vec::with_capacity(numbering.order.len());
    {
        // Share only records already written by this session. On any I/O
        // error the caller aborts the module, so no partial file is published.
        let mut published = session.published.lock().unwrap_or_else(|e| e.into_inner());
        let path = dir.map(|d| d.join(&theory_file));
        let empty = Default::default();
        let have = if path.as_ref() == Some(&published.path) {
            &published.have
        } else {
            &empty
        };
        let mut new = Vec::new();
        if !have.contains(rules_digest) {
            new.push((rules_digest.clone(), rules_line.clone()));
        }
        let mut done = BTreeMap::new();
        for &k in &numbering.order {
            digests.push(source_digest(&mut done, &entries, k, have, &mut new)?);
        }
        if let Some(path) = path {
            if published.path != path {
                *published = PublishedTheory {
                    path: path.clone(),
                    ..Default::default()
                };
            }
            if let Err(e) = published.append(&path, theory, new) {
                *published = PublishedTheory::default();
                return Ok(Err(e));
            }
        }
    }
    let ids = &numbering.ids;
    let texts: Vec<String> = unfit.iter().map(encode).collect();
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
        let mut head = outside(&scan.reasons);
        head["forced"] = true.into();
        head
    } else {
        header(theory, lemma)
    };
    let induction = ex.proof.get("method").and_then(Value::as_str) == Some("induction");
    head["theoryFile"] = json!(&theory_file);
    if induction && !ex.restrictions.is_null() {
        head["restrictions"] = std::mem::take(&mut ex.restrictions);
    }
    head["rules"] = rules_digest.as_str().into();
    head["sources"] = digests.into();
    let head = head.to_string();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"logs\":");
    table.write(ids, out);
    out.push_str(",\"proof\":");
    out.push_json(&ex.proof);
    out.push_str(",\"prunedOther\":[");
    for (i, o) in other.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(o);
    }
    out.push_str("]}");
    Ok(Ok(CertificateSummary::Proof {
        theory_file,
        induction,
        numeric,
    }))
}
