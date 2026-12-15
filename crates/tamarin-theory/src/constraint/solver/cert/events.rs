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
    outside: Vec<String>,
    /// The event holds an unsupported built-in symbol
    /// ([`outside_builtin_in`]).
    builtin: bool,
    /// How the writer shortens the event ([`pack_marks`]), in the order in
    /// which the fields enter the tables.
    pack: Vec<PackEdit>,
    /// A `source` event: its `srcId` and `caseId`.
    source: Option<(Value, Value)>,
    /// A `node` event of a rule without variants (its `variants`, which
    /// the text leaves out, is `false`).
    no_variants: bool,
}

/// A field of an event that the writer writes as a number: `0` (a list
/// equal to another field of the event), or its number in a table of the
/// log table ([`LogFields`]).
#[derive(Debug, Clone, Copy)]
pub(super) struct PackEdit {
    /// The field's place in the event's text.
    pub(super) start: u32,
    pub(super) end: u32,
    pub(super) kind: PackKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum PackKind {
    Zero,
    Var,
    Unifiers,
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
            value_reasons(ev, &mut reasons);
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
        outside: Vec<String>,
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
        let hole = &ev["app"];
        let mut marks = Vec::new();
        pack_marks(ev, &mut marks);
        marks.push((hole, PackKind::Zero));
        let at: FastMap<usize, usize> = marks
            .iter()
            .enumerate()
            .map(|(i, (v, _))| (*v as *const Value as usize, i))
            .collect();
        let mut places = vec![(0, 0); marks.len()];
        let mut outer = Vec::new();
        encode_marked(ev, &at, &mut outer, &mut places);
        let outer = String::from_utf8(outer).expect("JSON text is UTF-8");
        let (hole_start, hole_end) = places.pop().expect("the place of `app`");
        debug_assert_eq!(&outer[hole_start..hole_end], "[]");
        // the text, with the place of each event of `app` in it
        let mut text = String::with_capacity(
            outer.len() + app.iter().map(|e| e.text.len() + 1).sum::<usize>(),
        );
        text.push_str(&outer[..hole_start]);
        text.push('[');
        let mut offsets = Vec::with_capacity(app.len());
        for (i, e) in app.iter().enumerate() {
            if i > 0 {
                text.push(',');
            }
            offsets.push(text.len());
            text.push_str(&e.text);
        }
        text.push(']');
        let shift = text.len() - hole_end;
        text.push_str(&outer[hole_end..]);
        let moved = |at: usize| if at >= hole_end { at + shift } else { at };
        // the edits of the event (in the order of `pack_marks`: its own
        // fields, then those of its application's events)
        let own = marks
            .iter()
            .zip(&places)
            .map(|((_, kind), &(start, end))| PackEdit {
                start: moved(start) as u32,
                end: moved(end) as u32,
                kind: *kind,
            });
        let nested = app.iter().zip(&offsets).flat_map(|(e, &off)| {
            e.pack().iter().map(move |edit| PackEdit {
                start: edit.start + off as u32,
                end: edit.end + off as u32,
                kind: edit.kind,
            })
        });
        let pack: Vec<PackEdit> = own.chain(nested).collect();
        let srcs = src_refs(&text);
        // (the reasons of an event of `app` are those of its own text, if
        // that text could have any by itself)
        let outside = if may_be_outside(&text) {
            let mut reasons = std::collections::BTreeSet::new();
            value_reasons(ev, &mut reasons);
            for e in app {
                if may_be_outside(&e.text) {
                    reasons.extend(e.outside().iter().cloned());
                } else if has_unlisted_kind(&e.text) {
                    value_reasons(&event_value(e), &mut reasons);
                }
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
            debug_assert_eq!(
                plain
                    .pack()
                    .iter()
                    .map(|e| (e.start, e.end, e.kind))
                    .collect::<Vec<_>>(),
                pack.iter()
                    .map(|e| (e.start, e.end, e.kind))
                    .collect::<Vec<_>>()
            );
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
    pub(super) fn outside(&self) -> &[String] {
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

/// The fields of the event `e` that the writer replaces by numbers, in
/// the order in which they enter the tables.  Only fields whose types are
/// fixed by the event schema are shortened, and a source's nested
/// application uses the same tables as its parent.
fn pack_marks<'v>(e: &'v Value, marks: &mut Vec<(&'v Value, PackKind)>) {
    match e.get("ev").and_then(Value::as_str) {
        Some("eqs") => {
            if let Some(us) = e.get("unifiers")
                && us.as_array().is_some_and(|xs| xs.len() > 1)
            {
                marks.push((us, PackKind::Unifiers));
            }
            for (field, other) in [("eqs", "posed"), ("chosen", "free")] {
                if e[field].is_array() && e[field] == e[other] {
                    marks.push((&e[field], PackKind::Zero));
                }
            }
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
                for pair in ps.iter().filter_map(Value::as_array) {
                    marks.extend(pair.iter().map(|x| (x, PackKind::Var)));
                }
            }
            if let Some(Value::Array(app)) = e.get("app") {
                for event in app {
                    pack_marks(event, marks);
                }
            }
        }
        _ => {}
    }
}

/// The edits of [`pack_marks`] in the text `text` of the event `ev`.
fn pack_edits(ev: &Value, text: &str) -> Vec<PackEdit> {
    let mut marks = Vec::new();
    pack_marks(ev, &mut marks);
    if marks.is_empty() {
        return Vec::new();
    }
    let at: FastMap<usize, usize> = marks
        .iter()
        .enumerate()
        .map(|(i, (v, _))| (*v as *const Value as usize, i))
        .collect();
    let mut places = vec![(0, 0); marks.len()];
    let mut out = Vec::with_capacity(text.len());
    encode_marked(ev, &at, &mut out, &mut places);
    debug_assert_eq!(out, text.as_bytes());
    marks
        .iter()
        .zip(places)
        .map(|((_, kind), (start, end))| PackEdit {
            start: start as u32,
            end: end as u32,
            kind: *kind,
        })
        .collect()
}

/// `v` as JSON text (as [`encode`] writes it), with the place in it of each
/// value of `at` (by address; its index into `places`).
fn encode_marked(
    v: &Value,
    at: &FastMap<usize, usize>,
    out: &mut Vec<u8>,
    places: &mut [(usize, usize)],
) {
    let start = out.len();
    pub(super) fn write(out: &mut Vec<u8>, v: &(impl serde::Serialize + ?Sized)) {
        serde_json::to_writer(out, v).expect("a JSON value is serializable");
    }
    if let Some(&i) = at.get(&(v as *const Value as usize)) {
        write(out, v);
        places[i] = (start, out.len());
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
        self.block_list()
            .into_iter()
            .flat_map(|block| block.events.iter())
            .chain(self.last.iter())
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
        blocks
            .into_iter()
            .rev()
            .flat_map(|block| block.events.iter())
            .chain(self.last.iter())
    }

    /// The events of the blocks that `seen` does not have yet, in no
    /// particular order, for a walk that needs each event once.
    pub(super) fn unseen(&self, seen: &mut SeenBlocks) -> Vec<&Event> {
        let mut events: Vec<&Event> = self.last.iter().collect();
        let mut next = self.blocks.as_ref();
        while let Some(block) = next {
            // a block that was seen was seen with all before it
            if !seen.0.insert(Arc::as_ptr(block) as usize) {
                break;
            }
            events.extend(block.events.iter());
            next = block.before.as_ref();
        }
        events
    }

    /// What tells this list from every other one that is alive.
    pub(super) fn identity(&self) -> (usize, Vec<usize>) {
        (
            self.blocks.as_ref().map_or(0, |b| Arc::as_ptr(b) as usize),
            self.last
                .iter()
                .map(|e| Arc::as_ptr(e) as *const u8 as usize)
                .collect(),
        )
    }
}
