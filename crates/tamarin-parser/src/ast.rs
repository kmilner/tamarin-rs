// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Surface-syntax AST for `.spthy` files: the loose tree [`crate::parser`]
//! produces and `tamarin-theory` (wellformedness, elaboration) consumes.
//!
//! Nodes mirror Tamarin's concrete syntax rather than any single Haskell type —
//! the HS parser builds straight into the semantic `Theory`, so this is a
//! syntax-level staging form that a later elaboration pass lowers. [`Theory`] is
//! the root; every other type hangs off its [`TheoryItem`] stream.

use std::collections::BTreeMap;

use tamarin_term::lterm::LSort;
pub use tamarin_term::tags::{FactAnnotation, LemmaAttr, TraceQuantifier};

// =============================================================================
// Top-level theory
// =============================================================================

#[derive(Debug, Clone, PartialEq)]
pub struct Theory {
    pub is_diff: bool,
    pub name: String,
    pub configuration: Option<String>,
    pub items: Vec<TheoryItem>,
}

/// Theory options accepted by the surface grammar, in canonical print order.
///
/// Keeping their spelling and ordering here gives the parser and the semantic
/// theory representation one source of truth.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(usize)]
pub enum DeclarableOption {
    TranslationProgress,
    TranslationAllowPatternLookups,
    TranslationStateOptimisation,
    TranslationAsynchronousChannels,
    TranslationCompressEvents,
}

impl DeclarableOption {
    pub const ALL: [Self; 5] = [
        Self::TranslationProgress,
        Self::TranslationAllowPatternLookups,
        Self::TranslationStateOptimisation,
        Self::TranslationAsynchronousChannels,
        Self::TranslationCompressEvents,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::TranslationProgress => "translation-progress",
            Self::TranslationAllowPatternLookups => "translation-allow-pattern-lookups",
            Self::TranslationStateOptimisation => "translation-state-optimisation",
            Self::TranslationAsynchronousChannels => "translation-asynchronous-channels",
            Self::TranslationCompressEvents => "translation-compress-events",
        }
    }

    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|option| option.as_str() == name)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum TheoryItem {
    Builtins(Vec<String>),
    Functions(Vec<FunctionDecl>),
    Equations {
        convergent: bool,
        eqs: Vec<Equation>,
    },
    Macros(Vec<Macro>),
    Predicates(Vec<Predicate>),
    Options(Vec<String>),
    Heuristic {
        raw: String,
        source_file: Option<String>,
    },
    Tactic(Tactic),
    Restriction(Restriction),
    LegacyAxiom(Restriction),
    Rule(Rule),
    IntrRule(IntruderRule),
    Lemma(Lemma),
    DiffLemma(DiffLemma),
    AccLemma(AccLemma),
    CaseTest(CaseTest),
    ProcessDef(ProcessDef),
    TopLevelProcess(Process),
    EquivLemma(Process, Process),
    DiffEquivLemma(Process),
    Export {
        tag: String,
        body: String,
    },
    FormalComment {
        header: String,
        body: String,
    },
}

// =============================================================================
// Functions / equations / macros / predicates / restrictions
// =============================================================================

#[derive(Debug, Clone, PartialEq)]
pub struct FunctionDecl {
    pub name: String,
    pub arg_types: Vec<Option<String>>,
    pub out_type: Option<String>,
    pub private: bool,
    pub destructor: bool,
    /// `[AC]`: the symbol is a user-defined associative-commutative operator
    /// (HS `ACstate IsAC`).  HS requires such a symbol to be binary and
    /// registers it as an `ACfctUser` rather than a `NoEqUser` symbol; a binary
    /// one is additionally usable in infix notation (`Parser::acterm`).
    pub ac: bool,
    /// `[NDC]`: the "no deconstruction chain" property is asserted for the
    /// trace intruder rules (HS `NDCstate IsNDC`).
    pub ndc: bool,
    /// `[NDC-diff]`: the "no deconstruction chain" property is asserted for the
    /// diff-mode intruder rules (HS `NDCstate IsNDCDiff`).
    ///
    /// The symbol's NDC state is the join of the two flags (HS `function`,
    /// Theory/Text/Parser/Signature.hs): neither = `NotNDC`, `ndc`
    /// alone = `IsNDC`, `ndc_diff` alone = `IsNDCDiff`, both = `IsNDCBoth`.
    pub ndc_diff: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Equation {
    pub lhs: Term,
    pub rhs: Term,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Macro {
    pub name: String,
    pub args: Vec<VarSpec>,
    pub body: Term,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Predicate {
    pub fact: Fact,
    pub formula: Formula,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Restriction {
    pub name: String,
    pub formula: Formula,
    pub attributes: Vec<RestrictionAttr>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum RestrictionAttr {
    LeftRestriction,
    RightRestriction,
}

// =============================================================================
// Rules
// =============================================================================

#[derive(Debug, Clone, PartialEq)]
pub struct Rule {
    pub name: String,
    pub attributes: Vec<RuleAttr>,
    /// HS `letBlock`'s bindings, in source order.  The body below is as
    /// written; elaboration applies the bindings (HS `apply subst`,
    /// Theory/Text/Parser/Rule.hs).
    pub lets: Vec<(VarSpec, Term)>,
    pub premises: Vec<Fact>,
    pub actions: Vec<Fact>,
    pub conclusions: Vec<Fact>,
    pub embedded_restrictions: Vec<Formula>,
    pub variants: Vec<Rule>,
    pub left_right: Option<(Box<Rule>, Box<Rule>)>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct IntruderRule {
    pub name: IntruderRuleName,
    pub premises: Vec<Fact>,
    pub actions: Vec<Fact>,
    pub conclusions: Vec<Fact>,
}

/// The name after the constructor or destructor prefix, as stored in a deduction rule.
#[derive(Debug, Clone, PartialEq)]
pub enum IntruderRuleName {
    Constructor(String),
    Destructor { name: String, limit: i64 },
}

#[derive(Debug, Clone, PartialEq)]
pub enum RuleAttr {
    Color(String),
    NoDerivCheck,
    Role(String),
    IsSapicRule,
    /// `process="..."` — the rendered `prettySapicTopLevel'` of a
    /// SAPIC-generated rule's subprocess.  HS's rule-attribute PARSER ignores
    /// a user-written `process=` (`parseAndIgnore`, Parser/Rule.hs), so this
    /// variant is never produced by the parser; it is synthesised only by the
    /// SAPIC translation when it injects generated rules into the parsed theory
    /// (so the pretty-printer renders the `process="..."` attribute).
    Process(String),
    External(String, Option<String>),
}

// =============================================================================
// Lemmas / accountability / case tests / proof skeletons
// =============================================================================

#[derive(Debug, Clone, PartialEq)]
pub struct Lemma {
    pub name: String,
    /// Included fragment that declared this lemma. `None` denotes the root
    /// theory, whose filename is supplied by the loading surface.
    pub source_file: Option<String>,
    pub attributes: Vec<LemmaAttr>,
    pub trace_quantifier: TraceQuantifier,
    pub formula: Formula,
    pub proof: Option<ProofSkeleton>,
    /// The verbatim source text of the lemma (from the `lemma` keyword up to
    /// and including the trailing whitespace/comments after its proof
    /// skeleton), with comments stripped.  Mirrors HS `_lPlaintext`
    /// (`ProtoLemma`, `Items/LemmaItem.hs`), which the parser fills from
    /// `removeComments $ take (length start - length end) start`
    /// (`Theory/Text/Parser/Lemma.hs`).  Used only by the interactive web
    /// server's Edit-lemma form (never rendered by `--prove`).
    pub plaintext: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct DiffLemma {
    pub name: String,
    /// Included fragment that declared this diff lemma.
    pub source_file: Option<String>,
    pub attributes: Vec<LemmaAttr>,
    pub proof: Option<ProofSkeleton>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct AccLemma {
    pub name: String,
    /// Included fragment that declared this accountability lemma.
    pub source_file: Option<String>,
    pub attributes: Vec<LemmaAttr>,
    pub formula: Formula,
    pub case_test_idents: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CaseTest {
    pub name: String,
    pub formula: Formula,
}

/// Structured skeleton parse — mirrors HS's
/// `LTree (ProofStep ProofMethod (Maybe System))` produced by
/// `Theory.Text.Parser.Proof.startProofSkeleton`
/// (lib/theory/src/Theory/Text/Parser/Proof.hs).
///
/// The skeleton is the *static* tree as written in the `.spthy` source,
/// before any prover is run; `by sorry` leaves are the placeholders
/// `replaceSorryProver` (HS: Theory/Proof.hs) replaces with
/// auto-prover output at proof-replay time.
#[derive(Debug, Clone, PartialEq)]
pub struct ProofSkeleton {
    /// Raw source text of the proof skeleton.
    pub raw: String,
    /// Structured regular-proof parse of `raw`. Always `Some` for a regular
    /// lemma parsed from source; diff lemmas keep this as `None` because their
    /// separately validated methods are not executable by regular replay.
    pub tree: Option<ParsedProofTree>,
}

/// One node of the parsed proof skeleton.
///
/// Mirrors HS's `LNode (ProofStep ProofMethod ()) (Map CaseName ProofSkeleton)`
/// from lib/theory/src/Theory/Text/Parser/Proof.hs:
///
/// ```haskell
/// proofSkeleton =
///     solvedProof <|> finalProof <|> interProof
///   where
///     solvedProof = symbol "SOLVED" *> pure (LNode (ProofStep (Finished Solved) ()) M.empty)
///     finalProof = do
///         method <- symbol "by" *> proofMethod
///         return (LNode (ProofStep method ()) M.empty)
///     interProof = do
///         method <- proofMethod
///         cases  <- (sepBy oneCase (symbol "next") <* symbol "qed") <|>
///                   ((return . (,) "") <$> proofSkeleton          )
///         return (LNode (ProofStep method ()) (M.fromList cases))
///     oneCase = (,) <$> (symbol "case" *> identifier) <*> proofSkeleton
/// ```
///
/// `cases` is the `M.fromList` map: ordered by name, and the last of several
/// cases with one name wins.
#[derive(Debug, Clone, PartialEq)]
pub struct ParsedProofTree {
    pub method: ParsedMethod,
    pub cases: BTreeMap<String, ParsedProofTree>,
}

/// Parsed proof method.  Mirrors the `ProofMethod` values HS's
/// `proofMethod` (Theory/Text/Parser/Proof.hs) produces, plus
/// `SolvedLeaf` for the `SOLVED` keyword, which HS reads at the skeleton
/// level (`solvedProof`, Theory/Text/Parser/Proof.hs).
#[derive(Debug, Clone, PartialEq)]
pub enum ParsedMethod {
    /// `sorry` (HS `Sorry Nothing`).  This is the placeholder
    /// `replaceSorryProver` replaces.
    Sorry,
    /// `contradiction` (HS `Finished (Contradictory Nothing)`).
    Contradiction,
    /// `simplify` (HS `Simplify`).
    Simplify,
    /// `induction` (HS `Induction`).
    Induction,
    /// `solve( <goal> )` (HS `SolveGoal <goal>`).
    SolveGoal(GoalSpec),
    /// `SOLVED` (HS `Finished Solved`).
    SolvedLeaf,
    /// `UNFINISHABLE` (HS `Finished Unfinishable`).
    Unfinishable,
    /// `INVALIDATED` (HS `Invalidated`).
    Invalidated,
}

/// The goal of a stored `solve( ... )` step.
///
/// [`crate::parser::parse_parens_goal`] builds these from HS's `goal` grammar
/// (Theory/Text/Parser/Proof.hs); they mirror the HS `Goal`
/// constructors (Constraints.hs) over surface terms and formulas
/// instead of `LNTerm`s and `LNGuarded`s.
#[derive(Debug, Clone, PartialEq)]
pub enum GoalSpec {
    /// `Fact( args... ) @ #i` — HS `ActionG LVar LNFact`.
    Action(VarSpec, Fact),
    /// `(#i, n) ~~> (#j, m)` — HS `ChainG NodeConc NodePrem`.  Both node
    /// variables carry their index, and both natural indices are kept.
    Chain((VarSpec, u64), (VarSpec, u64)),
    /// `Fact( args... ) ▶<n> #i` — HS `PremiseG NodePrem LNFact`.  The
    /// premise index is the subscript after `▶`.
    Premise((VarSpec, u64), Fact),
    /// `splitEqs(N)` — HS `SplitG SplitId`.
    Split(i64),
    /// `gf1 ∥ gf2 ∥ ...` — HS `DisjG (Disj LNGuarded)`.  Each disjunct is a
    /// `plainFormula`; HS's `guardedFormula`
    /// (Theory/Text/Parser/Formula.hs) turns it into an `LNGuarded`,
    /// which `tamarin_theory::elaborate::goal_from_parsed` does here.
    Disj(Vec<Formula>),
    /// `<small> ⊏ <big>` — HS `SubtermG (LNTerm, LNTerm)`.
    Subterm(Term, Term),
}

// =============================================================================
// Tactics
// =============================================================================

/// A tactic function call carries both its printable spelling and its predicate.
/// The spelling includes every argument, including any ignored by the predicate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectorLeaf {
    source: String,
    predicate: SelectorPredicate,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectorPredicate {
    Regex {
        pattern: String,
    },
    IsFactName {
        name: String,
    },
    IsInFactTerms {
        pattern: String,
    },
    DhreNoise {
        oracle_type: String,
    },
    DefaultNoise {
        goal_pattern: String,
        oracle_type: Option<String>,
    },
    ReasonableNoncesNoise {
        oracle_type: String,
    },
    NonAbsurdConstraint {
        oracle_type: String,
    },
    Unknown {
        name: String,
    },
}

impl SelectorLeaf {
    pub fn new(name: &str, first: String, rest: Vec<String>) -> Self {
        let mut source = format!("{name} \"{first}\"");
        for param in &rest {
            source.push_str(" \"");
            source.push_str(param);
            source.push('"');
        }

        let predicate = match name {
            "regex" => SelectorPredicate::Regex { pattern: first },
            "isFactName" => SelectorPredicate::IsFactName { name: first },
            "isInFactTerms" => SelectorPredicate::IsInFactTerms { pattern: first },
            "dhreNoise" => SelectorPredicate::DhreNoise { oracle_type: first },
            "defaultNoise" => SelectorPredicate::DefaultNoise {
                goal_pattern: first,
                oracle_type: rest.into_iter().next(),
            },
            "reasonableNoncesNoise" => {
                SelectorPredicate::ReasonableNoncesNoise { oracle_type: first }
            }
            "nonAbsurdConstraint" => SelectorPredicate::NonAbsurdConstraint { oracle_type: first },
            _ => SelectorPredicate::Unknown { name: name.into() },
        };
        Self { source, predicate }
    }

    pub fn source(&self) -> &str {
        &self.source
    }

    pub fn predicate(&self) -> &SelectorPredicate {
        &self.predicate
    }
}

/// A boolean selector expression from one line of a priority block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectorExpr {
    Leaf(SelectorLeaf),
    Not(Box<SelectorExpr>),
    And(Box<SelectorExpr>, Box<SelectorExpr>),
    Or(Box<SelectorExpr>, Box<SelectorExpr>),
}

/// A parsed `prio:`/`deprio:` block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrioBlock {
    pub ranking: String,
    pub selectors: Vec<SelectorExpr>,
}

/// A structured tactic declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tactic {
    pub name: String,
    pub presort: char,
    pub prios: Vec<PrioBlock>,
    pub deprios: Vec<PrioBlock>,
}

// =============================================================================
// Processes (SAPIC)
// =============================================================================

#[derive(Debug, Clone, PartialEq)]
pub struct ProcessDef {
    pub name: String,
    pub vars: Option<Vec<VarSpec>>,
    pub body: Process,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Process {
    Null,
    Action {
        action: SapicAction,
        body: Box<Process>,
    },
    Comb {
        comb: ProcessComb,
        left: Box<Process>,
        right: Box<Process>,
    },
    /// All bindings in a let group share one failure branch.
    Let {
        bindings: Vec<(Term, Term)>,
        body: Box<Process>,
        otherwise: Box<Process>,
    },
    Replication(Box<Process>),
    /// Process called by name (with optional argument list).
    Call {
        name: String,
        args: Vec<Term>,
    },
    /// (...) @ term — annotation
    AtAnnotation(Box<Process>, Term),
}

#[derive(Debug, Clone, PartialEq)]
pub enum SapicAction {
    New(VarSpec),
    Insert(Term, Term),
    Delete(Term),
    ChIn {
        chan: Option<Term>,
        msg: Term,
    },
    ChOut {
        chan: Option<Term>,
        msg: Term,
    },
    Lock(Term),
    Unlock(Term),
    Event(Fact),
    /// embedded MSR rule
    Msr {
        prems: Vec<Fact>,
        acts: Vec<Fact>,
        concs: Vec<Fact>,
        restrictions: Vec<Formula>,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum ProcessComb {
    Parallel,
    Ndc,
    /// `if cond then ... else ...`
    Cond(Condition),
    /// `lookup t as v in ... else ...`
    Lookup(Term, VarSpec),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Condition {
    Eq(Term, Term),
    Formula(Formula),
}

// =============================================================================
// Facts
// =============================================================================

/// HS `Fact` ignores its annotations in equality and ordering
/// (Theory/Model/Fact.hs) and holds them in a `S.Set`, where they
/// have no order at all; the derive here reads `annotations` as an ordered
/// list, so this equality is finer than HS's.  Only test assertions compare a
/// parsed fact — the elaborated `tamarin_theory::fact::Fact` that production
/// code compares does drop them, through a hand-written `PartialEq` carrying
/// the same cite.
#[derive(Debug, Clone, PartialEq)]
pub struct Fact {
    pub persistent: bool,
    pub name: String,
    pub args: Vec<Term>,
    pub annotations: Vec<FactAnnotation>,
}

// =============================================================================
// Formulas
// =============================================================================

#[derive(Debug, Clone, PartialEq)]
pub enum Formula {
    False,
    True,
    Atom(Atom),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    Iff(Box<Formula>, Box<Formula>),
    Forall(Vec<VarSpec>, Box<Formula>),
    Exists(Vec<VarSpec>, Box<Formula>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Atom {
    Eq(Term, Term),
    Less(Term, Term),     // tp < tp
    LessMset(Term, Term), // t (<) t
    Subterm(Term, Term),
    /// `F @ t`
    Action(Fact, Term),
    /// `last(t)`
    Last(Term),
    /// predicate (parsed as fact)
    Pred(Fact),
}

// =============================================================================
// Terms
// =============================================================================

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    Var(VarSpec),
    PubLit(String),   // 'foo'
    FreshLit(String), // ~'n'
    NatLit(String),   // %'n'
    NumberOne,        // 1
    NatOne,           // 1:nat / %1
    DhNeutral,
    /// Function or operator application by name.
    App(String, Vec<Term>),
    /// `op{arg1}arg2` algebraic syntax.
    AlgApp(String, Box<Term>, Box<Term>),
    /// Pair / tuple `<a, b, c>` (right-associative).
    Pair(Vec<Term>),
    /// `diff(a, b)`
    Diff(Box<Term>, Box<Term>),
    /// AC binary operations (left-associative).
    BinOp(BinOp, Box<Term>, Box<Term>),
    /// SAPIC pattern-match syntax `=t`: literal-match the inner term rather
    /// than bind it.
    PatMatch(Box<Term>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Exp,     // ^
    Mult,    // *
    Union,   // + or ++
    Xor,     // XOR or ⊕
    NatPlus, // %+
    /// A user-declared `[AC]` function symbol, applied infix (`(x add y)`).
    /// Carries the bare symbol name; the rendered separator is the name
    /// surrounded by spaces.  The name is interned, which is what lets the
    /// variant borrow it for `'static` and keep the enum `Copy`.
    AcFct(&'static str),
}

impl BinOp {
    /// The string HS `prettyTerm` puts between the operands of this operator.
    ///
    /// The five builtin operators are the literal separators of `prettyTerm`'s
    /// `ppTerms`/`exp` arms (`*`, `⊕`, `++`, `%+`, `^`; Term/Term.hs).
    /// A user-declared `[AC]` symbol is separated by `" " ++ BC.unpack f ++ " "`
    /// (Term/Term.hs), i.e. its name with the spaces included, so that one
    /// arm owns a `String`.
    ///
    /// This is the single separator table: printers that need a `&'static str`
    /// (the `LNTerm` printer hands separators to a `Doc`) intern the owned arm.
    pub fn separator(&self) -> std::borrow::Cow<'static, str> {
        use std::borrow::Cow;
        match self {
            BinOp::Exp => Cow::Borrowed("^"),
            BinOp::Mult => Cow::Borrowed("*"),
            BinOp::Union => Cow::Borrowed("++"),
            BinOp::Xor => Cow::Borrowed("\u{2295}"),
            BinOp::NatPlus => Cow::Borrowed("%+"),
            BinOp::AcFct(name) => Cow::Owned(format!(" {name} ")),
        }
    }
}

/// A variable occurrence: HS `LVar` plus the SAPIC type annotation HS keeps
/// beside it in `SapicLVar` (Theory/Sapic/Term.hs).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarSpec {
    pub name: String,
    pub idx: u64,
    pub sort: LSort,
    pub typ: Option<String>, // SAPIC type annotation
    /// A quantifier in an embedded SAPIC restriction can bind `=x` independently of `x`.
    pub matched_binder: bool,
}
