//! Small pieces of Lean text that every part of a generated module shares:
//! the names of its declarations, and the head of a namespace block.
use std::fmt::Display;

/// The names of a module's declarations. The DSL elaborates the theory into
/// `«T».deep` and each lemma into `«T».«L»`; the evidence for the lemmas is
/// in `«T».Certified`, and the trace replays in `TamarinReplay.«T»`.
#[derive(Clone, Copy)]
pub(super) struct Names<'a> {
    ns: &'a str,
}

impl<'a> Names<'a> {
    pub(super) fn new(ns: &'a str) -> Self {
        Self { ns }
    }

    /// The theory's own namespace, `«T»`.
    pub(super) fn theory(self) -> &'a str {
        self.ns
    }

    /// `«T».Certified`.
    pub(super) fn certified(self) -> String {
        format!("{}.Certified", self.ns)
    }

    /// `«T».Certified.«L»`, a lemma's evidence.
    pub(super) fn certified_lemma(self, ident: &str) -> String {
        format!("{}.Certified.{ident}", self.ns)
    }

    /// `TamarinReplay.«T»`, the model the trace replays use.
    pub(super) fn replay(self) -> String {
        // The helper root must also be distinct from the theory itself.
        let mut root = String::from("TamarinReplay");
        if super::lean_ident(&root) == self.ns {
            root.push('_');
        }
        format!("{root}.{}", self.ns)
    }

    /// `TamarinReplay.«T».«L»`, a lemma's trace replay.
    pub(super) fn replay_lemma(self, ident: &str) -> String {
        format!("{}.{ident}", self.replay())
    }

    /// `_root_.«T».«X»`, an item of the embedded theory (a lemma or rule),
    /// from inside any namespace.
    pub(super) fn item(self, ident: &str) -> String {
        format!("_root_.{}.{ident}", self.ns)
    }

    /// `_root_.«T».deep`, the embedded theory's data.
    pub(super) fn deep(self) -> String {
        format!("_root_.{}.deep", self.ns)
    }
}

/// A name that resolves from inside any namespace.
pub(super) fn root(name: &str) -> String {
    format!("_root_.{name}")
}

/// The head of a `namespace … end` block: the namespace, then its `open`
/// lines and options, which end with the block.
pub(super) struct Block {
    pub(super) name: String,
    lines: Vec<String>,
}

impl Block {
    pub(super) fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            lines: Vec::new(),
        }
    }

    /// One `open` line with these space-separated namespaces.
    pub(super) fn open(mut self, namespaces: impl Display) -> Self {
        self.lines.push(format!("open {namespaces}"));
        self
    }

    pub(super) fn option(mut self, option: &str, value: impl Display) -> Self {
        self.lines.push(format!("set_option {option} {value}"));
        self
    }

    /// The lines that open the block.
    pub(super) fn head(&self) -> String {
        let mut head = format!("namespace {}", self.name);
        for line in &self.lines {
            head.push('\n');
            head.push_str(line);
        }
        head
    }
}

/// `theorem name : statement := proof`, laid out over three lines.
pub(super) fn theorem(name: &str, statement: &str, proof: &str) -> String {
    format!("theorem {name} :\n    {statement} :=\n  {proof}")
}

/// The command that reports the axioms a declaration depends on.
pub(super) fn print_axioms(name: &str) -> String {
    format!("#print axioms {name}")
}
