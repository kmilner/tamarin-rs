//! Events: their interned text, what is found in them when they are
//! recorded, and the shared block lists of logs.

use super::*;

/// The application of a case of a precomputed source: the log of the
/// refined case continues the case's log (`base` events) with the events of
/// the application.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SourceApp {
    /// The source: its number in the session's table
    /// ([`CertSession::source_id`]).
    pub src: usize,
    /// The case: its place in the source's list of cases.
    pub case: usize,
    /// The number of events of the case's log.
    pub base: usize,
}

/// A branch that the solver dropped: why, and its log up to that point.
#[derive(Debug, Clone)]
pub(crate) struct Pruned {
    pub why: String,
    pub log: Events,
    /// Further fields of the entry: `method` and `unsupported` of the
    /// contradiction that refutes the branch.
    pub extra: Vec<(&'static str, Arc<Value>)>,
    /// The application of a source case whose refinement dropped the branch
    /// (the log is that of the refined case).
    pub app: Option<SourceApp>,
}

/// A single occurrence in a log. The outer pointer identifies a shared
/// prefix of two branches (see `LogTable`). The inner pointer shares
/// repeated JSON text even for unrelated branches.
pub(crate) type Event = Arc<Arc<EventText>>;

/// The JSON text of an event, with what the writer needs to know of it,
/// found once when the event is recorded: the writer does not parse the
/// events again.
#[derive(Debug)]
pub(crate) struct EventText {
    pub(super) text: Box<str>,
    /// `None` if the event refers to no source and is inside the fragment.
    extra: Option<Box<EventExtra>>,
}

#[derive(Debug, Default)]
struct EventExtra {
    /// The sources that the text refers to, in the order of the text.
    srcs: Vec<usize>,
    /// What [`collect_outside`] reports of the event.
    outside: Vec<FragmentIssue>,
    /// The event holds an unsupported built-in symbol
    /// ([`outside_builtin_in`]).
    builtin: bool,
    /// How the writer shortens the event ([`pack_marks`]), in the order in
    /// which the fields enter the tables.
    pack: Vec<PackEdit>,
    /// The complete event is a direct ordering of three variable references.
    direct_fresh: bool,
    /// A `source` event: its `srcId` and `caseId`.
    source: Option<(Value, Value)>,
    /// A `node` event of a rule without variants (its `variants`, which
    /// the text leaves out, is `false`).
    no_variants: bool,
}

/// A field the writer can replace with a reference or shorthand.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct PackEdit {
    /// The field's place in the event's text.
    pub(super) start: u32,
    pub(super) end: u32,
    pub(super) kind: PackKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum PackKind {
    Zero,
    SameAsFrom,
    Var,
    Identity,
    MapFrom,
    MapTo,
    Clause,
    NestedVar {
        tagged: bool,
    },
    Unifiers,
    /// A field on an outer source event. The first copy retains
    /// the field edits inside it. Later events can reuse that copy.
    Shared(SourceField),
    /// The outer rename.map or source.inst, containing tagged variable indices.
    Mapping,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum SourceField {
    New,
    App,
    Goal,
}

impl PackKind {
    // An outer field can contain ordinary edits. Visit its children when
    // encoding it, and drop the outer mark when splicing into another event.
    fn is_container(self) -> bool {
        matches!(self, Self::Shared(_) | Self::Mapping)
    }
}

impl PackEdit {
    /// The table key for an identity pair is its variable. Its compact
    /// JSON text is exactly `[v,v]`, with the comma at the midpoint.
    pub(super) fn field<'a>(&self, e: &'a EventText) -> &'a str {
        let text = &e.text[self.start as usize..self.end as usize];
        if self.kind == PackKind::Identity {
            &text[1..text.len() / 2]
        } else {
            text
        }
    }
}

impl std::ops::Deref for EventText {
    type Target = str;
    fn deref(&self) -> &str {
        &self.text
    }
}

impl EventText {
    /// The event `ev`, whose JSON text is `text`.
    pub(super) fn new(text: String, ev: &Value) -> Self {
        let srcs = src_refs(&text);
        let outside = if may_be_outside(&text) {
            let mut reasons = std::collections::BTreeSet::new();
            collect_outside(ev, &mut reasons);
            reasons.into_iter().collect()
        } else {
            Vec::new()
        };
        // (a term with such a symbol writes its kind)
        let builtin = text.contains("-builtin\"") && outside_builtin_in(ev);
        let pack = pack_edits(ev, &text);
        Self::with_extra(text, srcs, outside, builtin, pack, ev)
    }

    fn with_extra(
        text: String,
        srcs: Vec<usize>,
        outside: Vec<FragmentIssue>,
        builtin: bool,
        pack: Vec<PackEdit>,
        ev: &Value,
    ) -> Self {
        let source = source_fields(ev);
        let extra = (!srcs.is_empty()
            || !outside.is_empty()
            || builtin
            || !pack.is_empty()
            || source.is_some())
        .then(|| {
            Box::new(EventExtra {
                srcs,
                outside,
                builtin,
                pack,
                direct_fresh: ev["ev"] == "less"
                    && ev["why"] == "fresh value"
                    && ev["witness"].get("n").is_some()
                    && ev.as_object().is_some_and(|m| {
                        m.len() == 5 && m.contains_key("i") && m.contains_key("j")
                    }),
                source,
                no_variants: false,
            })
        });
        // (an allocation of the text's length: the allocator can shrink a
        // `String` in place without giving back its spare capacity)
        let text: Box<str> = if text.len() == text.capacity() {
            text.into_boxed_str()
        } else {
            text.as_str().into()
        };
        EventText { text, extra }
    }

    /// The event `ev` whose field `app` (which `ev` has as `[]`) holds the
    /// events `app`: the same as [`new`](Self::new) of the event with the
    /// values of `app`, without reading the events of `app` again.
    pub(super) fn spliced(ev: &Value, app: &[Event]) -> Self {
        let mut marks = Vec::new();
        table_fields(ev, &mut marks);
        let app_index = marks
            .iter()
            .position(|(_, kind)| *kind == PackKind::Shared(SourceField::App))
            .expect("a source application has an app array");
        pack_marks(ev, &mut marks);
        let mut outer = Vec::new();
        let mut pack = encode_fields(ev, &marks, &mut outer);
        let outer = String::from_utf8(outer).expect("JSON text is UTF-8");
        let hole = pack[app_index];
        let (hole_start, hole_end) = (hole.start as usize, hole.end as usize);
        debug_assert_eq!(&outer[hole_start..hole_end], "[]");
        // the text, with the place of each event of `app` in it
        let mut text = String::with_capacity(
            outer.len() + app.iter().map(|e| e.text.len() + 1).sum::<usize>(),
        );
        text.push_str(&outer[..hole_start]);
        text.push('[');
        // Append child edits after the outer fields, in table order.
        let own = pack.len();
        for (i, e) in app.iter().enumerate() {
            if i > 0 {
                text.push(',');
            }
            let offset = text.len() as u32;
            pack.extend(
                e.pack()
                    .iter()
                    .filter(|edit| !edit.kind.is_container())
                    .map(|edit| PackEdit {
                        start: edit.start + offset,
                        end: edit.end + offset,
                        kind: edit.kind,
                    }),
            );
            text.push_str(&e.text);
        }
        text.push(']');
        let shift = text.len() - hole_end;
        text.push_str(&outer[hole_end..]);
        pack[app_index].end += shift as u32;
        for edit in &mut pack[..own] {
            if edit.start >= hole.end {
                edit.start += shift as u32;
                edit.end += shift as u32;
            }
        }
        let srcs = src_refs(&text);
        // (the reasons of an event of `app` are those of its own text, if
        // that text could have any by itself)
        let outside = if may_be_outside(&text) {
            let mut reasons = std::collections::BTreeSet::new();
            collect_outside(ev, &mut reasons);
            for e in app {
                reasons.extend(e.outside().iter().cloned());
            }
            reasons.into_iter().collect()
        } else {
            Vec::new()
        };
        let builtin = (outer.contains("-builtin\"") && outside_builtin_in(ev))
            || app.iter().any(|e| e.builtin());
        #[cfg(debug_assertions)]
        {
            let mut whole = ev.clone();
            whole["app"] = app.iter().map(event_value).collect();
            debug_assert_eq!(text, encode(&whole));
            let plain = EventText::new(encode(&whole), &whole);
            debug_assert_eq!(plain.srcs(), srcs.as_slice());
            debug_assert_eq!(plain.outside(), outside.as_slice());
            debug_assert_eq!(plain.builtin(), builtin);
            debug_assert_eq!(plain.source(), source_fields(&whole).as_ref());
            debug_assert_eq!(plain.pack(), pack.as_slice());
        }
        Self::with_extra(text, srcs, outside, builtin, pack, ev)
    }

    /// The event, noted as a `node` event of a rule without variants.
    pub(super) fn of_rule_without_variants(mut self) -> Self {
        self.extra.get_or_insert_with(Box::default).no_variants = true;
        self
    }

    /// See [`EventExtra::no_variants`].
    pub(super) fn rule_without_variants(&self) -> bool {
        self.extra.as_ref().is_some_and(|x| x.no_variants)
    }

    /// The sources the event refers to, in the order of its text.
    pub(super) fn srcs(&self) -> &[usize] {
        self.extra.as_ref().map_or(&[], |x| &x.srcs)
    }

    /// What [`collect_outside`] reports of the event.
    pub(super) fn outside(&self) -> &[FragmentIssue] {
        self.extra.as_ref().map_or(&[], |x| &x.outside)
    }

    /// See [`outside_builtin_in`].
    pub(super) fn builtin(&self) -> bool {
        self.extra.as_ref().is_some_and(|x| x.builtin)
    }

    /// See [`EventExtra::pack`].
    pub(super) fn pack(&self) -> &[PackEdit] {
        self.extra.as_ref().map_or(&[], |x| &x.pack)
    }

    pub(super) fn direct_fresh(&self) -> bool {
        self.extra.as_ref().is_some_and(|x| x.direct_fresh)
    }

    /// See [`EventExtra::source`].
    pub(super) fn source(&self) -> Option<&(Value, Value)> {
        self.extra.as_ref().and_then(|x| x.source.as_ref())
    }
}

/// `srcId` and `caseId` of a `source` event `ev`.
fn source_fields(ev: &Value) -> Option<(Value, Value)> {
    (ev.get("ev").and_then(Value::as_str) == Some("source"))
        .then(|| (ev["srcId"].clone(), ev["caseId"].clone()))
}

/// A free variable has exactly these three fields. The standalone writer
/// can share it anywhere in a term, formula or substitution. Bound variables
/// have their own representation and are left intact.
fn mark_vars<'v>(v: &'v Value, key: &str, marks: &mut Vec<(&'v Value, PackKind)>) {
    match v {
        Value::Object(m)
            if m.len() == 3 && v["i"].is_u64() && v["n"].is_string() && v["s"].is_string() =>
        {
            // A term or binding already identifies its variable by the field "v".
            marks.push((v, PackKind::NestedVar { tagged: key != "v" }));
        }
        Value::Object(m) => m.iter().for_each(|(k, x)| mark_vars(x, k, marks)),
        Value::Array(xs) => xs.iter().for_each(|x| mark_vars(x, "", marks)),
        _ => {}
    }
}

/// The fields of the event `e` that the writer replaces by numbers, in
/// the order in which they enter the tables.  Only fields whose types are
/// fixed by the event schema are shortened, and a source's nested
/// application uses the same tables as its parent.
fn pack_marks<'v>(e: &'v Value, marks: &mut Vec<(&'v Value, PackKind)>) {
    // Skip fields already encoded as a whole or with their own references.
    let mut skip = Vec::new();
    let mut app = None;
    match e.get("ev").and_then(Value::as_str) {
        Some("less") if e["witness"].get("n").is_some() => {
            // A direct fresh ordering names just the two nodes and the variable.
            for key in ["i", "j", "witness"] {
                marks.push((&e[key], PackKind::Var));
            }
            return;
        }
        Some("allInst") if e["clause"].is_object() => {
            marks.push((&e["clause"], PackKind::Clause));
            skip.push("clause");
        }
        Some("eqs") => {
            if let Some(us) = e.get("unifiers")
                && (us.is_object() || us.as_array().is_some_and(|xs| xs.len() > 1))
            {
                marks.push((us, PackKind::Unifiers));
                skip.push("unifiers");
            }
            if let Some(Value::Array(xs)) = e.get("posedVars") {
                skip.push("posedVars");
                marks.extend(xs.iter().map(|x| (x, PackKind::Var)));
            }
            for (field, other) in [("eqs", "posed"), ("chosen", "free")] {
                if e[field].is_array() && e[field] == e[other] {
                    marks.push((&e[field], PackKind::Zero));
                    skip.push(field);
                }
            }
        }
        Some("eqSimp") if e["kept"].is_array() && e["kept"] == e["from"] => {
            marks.push((&e["kept"], PackKind::SameAsFrom));
            skip.push("kept");
        }
        Some(kind @ ("rename" | "source")) => {
            let (names, pairs) = if kind == "rename" {
                ("eliminated", "map")
            } else {
                ("new", "inst")
            };
            if let Some(Value::Array(xs)) = e.get(names) {
                marks.extend(xs.iter().map(|x| (x, PackKind::Var)));
            }
            if let Some(Value::Array(ps)) = e.get(pairs) {
                for pair in ps {
                    if let Some([x, y]) = pair.as_array().map(Vec::as_slice) {
                        if x == y {
                            marks.push((pair, PackKind::Identity));
                        } else {
                            marks.push((x, PackKind::MapFrom));
                            marks.push((y, PackKind::MapTo));
                        }
                    }
                }
            }
            skip.extend([names, pairs, "app"]);
            app = e.get("app").and_then(Value::as_array);
        }
        _ => {}
    }
    if let Some(obj) = e.as_object() {
        for (key, x) in obj {
            if !skip.contains(&key.as_str()) {
                mark_vars(x, key, marks);
            }
        }
    }
    if let Some(app) = app {
        for event in app {
            pack_marks(event, marks);
        }
    }
}

/// Only outer events have row numbers that other entries can refer to.
fn table_fields<'v>(ev: &'v Value, marks: &mut Vec<(&'v Value, PackKind)>) {
    let pairs = match ev["ev"].as_str() {
        Some("source") => {
            for (key, field) in [("new", SourceField::New), ("app", SourceField::App)] {
                if let Some(v @ Value::Array(_)) = ev.get(key) {
                    marks.push((v, PackKind::Shared(field)));
                }
            }
            if let Some(goal @ Value::Object(_)) = ev.get("goal") {
                marks.push((goal, PackKind::Shared(SourceField::Goal)));
            }
            "inst"
        }
        Some("rename") => "map",
        _ => return,
    };
    if let Some(v @ Value::Array(xs)) = ev.get(pairs)
        && !xs.is_empty()
        && xs
            .iter()
            .all(|p| matches!(p.as_array().map(Vec::as_slice), Some([_, _])))
    {
        marks.push((v, PackKind::Mapping));
    }
}

/// The edits of [`pack_marks`] in the text `text` of the event `ev`.
fn pack_edits(ev: &Value, text: &str) -> Vec<PackEdit> {
    let mut marks = Vec::new();
    table_fields(ev, &mut marks);
    pack_marks(ev, &mut marks);
    if marks.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(text.len());
    let edits = encode_fields(ev, &marks, &mut out);
    debug_assert_eq!(out, text.as_bytes());
    edits
}

/// Record byte ranges in table order even when fields occur in a
/// different order in the JSON text.
fn encode_fields(ev: &Value, marks: &[(&Value, PackKind)], out: &mut Vec<u8>) -> Vec<PackEdit> {
    let mut at = FastMap::default();
    let mut edits = Vec::with_capacity(marks.len());
    for &(field, kind) in marks {
        at.insert(field as *const Value as usize, edits.len());
        edits.push(PackEdit {
            start: 0,
            end: 0,
            kind,
        });
    }
    encode_marked(ev, &at, out, &mut edits);
    edits
}

/// `v` as JSON text (as [`encode`] writes it), with the place in it of each
/// value of `at` (by address; its index into `places`).
fn encode_marked(
    v: &Value,
    at: &FastMap<usize, usize>,
    out: &mut Vec<u8>,
    places: &mut [PackEdit],
) {
    let start = out.len();
    pub(super) fn write(out: &mut Vec<u8>, v: &(impl serde::Serialize + ?Sized)) {
        serde_json::to_writer(out, v).expect("a JSON value is serializable");
    }
    let mark = at.get(&(v as *const Value as usize)).copied();
    if let Some(i) = mark
        && !places[i].kind.is_container()
    {
        write(out, v);
        places[i].start = start as u32;
        places[i].end = out.len() as u32;
        return;
    }
    match v {
        Value::Array(xs) => {
            out.push(b'[');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                encode_marked(x, at, out, places);
            }
            out.push(b']');
        }
        Value::Object(m) => {
            out.push(b'{');
            for (i, (k, x)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                write(out, k);
                out.push(b':');
                encode_marked(x, at, out, places);
            }
            out.push(b'}');
        }
        scalar => write(out, scalar),
    }
    if let Some(i) = mark {
        places[i].start = start as u32;
        places[i].end = out.len() as u32;
    }
}

/// An interned event, found by its text.
#[derive(Debug, Clone)]
pub(super) struct Interned(pub(super) Arc<EventText>);

impl std::borrow::Borrow<str> for Interned {
    fn borrow(&self) -> &str {
        &self.0.text
    }
}

impl std::hash::Hash for Interned {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.text.hash(state);
    }
}

impl PartialEq for Interned {
    fn eq(&self, other: &Self) -> bool {
        self.0.text == other.0.text
    }
}

impl Eq for Interned {}

// Serialize directly into a UTF-8 buffer. Display's formatter sends each
// JSON token through a separate string formatting call.
pub(super) fn encode(value: &Value) -> String {
    serde_json::to_string(value).expect("a JSON Value is serializable")
}

pub(super) fn event_text(ev: &Value) -> Event {
    Arc::new(Arc::new(EventText::new(encode(ev), ev)))
}

/// The value of an event. The recorder reads its own events only, with
/// this one parser: their terms can nest deeper than the default limit of
/// the JSON parser (128), in particular inside a source application.
pub(super) fn event_value(ev: &Event) -> Value {
    use serde::Deserialize;
    let mut parser = serde_json::Deserializer::from_str(ev);
    parser.disable_recursion_limit();
    Value::deserialize(&mut parser).expect("an event is JSON text")
}

/// A list of events that shares its beginning with its copies: a system is
/// copied at every case distinction, and a dropped branch keeps its log.
#[derive(Debug, Clone, Default)]
pub(crate) struct Events {
    /// Attached at export, when the final proof order is known.
    step: Option<Event>,
    /// All but the last few events, newest block first.
    blocks: Option<Arc<EventBlock>>,
    last: Vec<Event>,
    /// The number of events.
    len: usize,
}

#[derive(Debug)]
struct EventBlock {
    before: Option<Arc<EventBlock>>,
    events: Vec<Event>,
}

impl Drop for EventBlock {
    /// Not recursive: a log has many blocks.
    fn drop(&mut self) {
        let mut next = self.before.take();
        while let Some(block) = next {
            match Arc::try_unwrap(block) {
                Ok(mut block) => next = block.before.take(),
                Err(_) => break,
            }
        }
    }
}

/// The blocks of logs that a walk has visited, by address.
#[derive(Default)]
pub(super) struct SeenBlocks(tamarin_utils::FastSet<usize>);

impl Events {
    /// The events a copy has to copy, at most.
    const BLOCK: usize = 32;

    pub(super) fn with_step(&self, step: &Event) -> Self {
        debug_assert!(self.step.is_none());
        Self {
            step: Some(step.clone()),
            len: self.len + 1,
            ..self.clone()
        }
    }

    pub(super) fn push(&mut self, ev: Event) {
        self.len += 1;
        self.last.push(ev);
        if self.last.len() >= Self::BLOCK {
            let events = std::mem::take(&mut self.last);
            self.blocks = Some(Arc::new(EventBlock {
                before: self.blocks.take(),
                events,
            }));
        }
    }

    /// The number of events.
    pub fn len(&self) -> usize {
        self.len
    }

    /// The blocks, oldest first.
    fn block_list(&self) -> Vec<&EventBlock> {
        let mut blocks = Vec::new();
        let mut next = self.blocks.as_deref();
        while let Some(block) = next {
            blocks.push(block);
            next = block.before.as_deref();
        }
        blocks.reverse();
        blocks
    }

    /// The events in order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Event> {
        let rest = self
            .block_list()
            .into_iter()
            .flat_map(|block| block.events.iter());
        self.step.iter().chain(rest).chain(self.last.iter())
    }

    /// The events of the blocks that `seen` does not have yet, in order,
    /// for a walk that needs each event once: a block that was seen was
    /// seen with all before it.
    pub(super) fn unseen_in_order(&self, seen: &mut SeenBlocks) -> impl Iterator<Item = &Event> {
        let mut blocks = Vec::new();
        let mut next = self.blocks.as_ref();
        while let Some(block) = next {
            if !seen.0.insert(Arc::as_ptr(block) as usize) {
                break;
            }
            blocks.push(block);
            next = block.before.as_ref();
        }
        let rest = blocks
            .into_iter()
            .rev()
            .flat_map(|block| block.events.iter());
        self.step.iter().chain(rest).chain(self.last.iter())
    }

    /// What tells this list from every other one that is alive.
    pub(super) fn identity(&self) -> (usize, Vec<usize>) {
        (
            self.blocks.as_ref().map_or(0, |b| Arc::as_ptr(b) as usize),
            self.step
                .iter()
                .chain(&self.last)
                .map(|e| Arc::as_ptr(e) as *const u8 as usize)
                .collect(),
        )
    }
}
