//! Selection of the algebra backend: Maude, or the in-process Lean library.
//! README.md, "Algebra backends", describes the three and what each trusts.
//!
//! Proved-only starts no Maude process. Its unifier, matcher and normalizer
//! are Lean exports that carry whole-command theorems; a unification may
//! instead be answered with native's family where a proved export certifies
//! it. Its families of variants come from the contract export of Maude's
//! listings, whose family is complete by its theorem, or are used only
//! after the Lean certificate checker accepted them. The Rust encoding of
//! requests and replies and the C/Lean runtime boundary remain trusted code.
//!
//! Native starts no Maude process either. It runs the code of the Maude
//! backend, whose Rust front ends answer most requests, and hands each
//! request that backend would send to Maude to the Lean library instead: the
//! port of Maude's unification algorithm, the matcher and normalizer
//! proved-only uses, and the contract export of Maude's variant listings,
//! behind which the generator of those listings and native's own variant
//! solvers propose families for the certificate checker.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AlgebraBackend {
    Maude,
    ProvedOnly,
    /// The Maude backend's code with every Maude request handed to the
    /// proved Lean exports.
    Native,
}

/// Maude is the default in every build: the other two backends need a build
/// with `lean-unification` and are chosen explicitly.
impl Default for AlgebraBackend {
    fn default() -> Self {
        Self::Maude
    }
}

impl AlgebraBackend {
    pub fn uses_maude(self) -> bool {
        self == Self::Maude
    }

    /// Whether a trusted Rust shortcut may decide that a match does not
    /// exist without asking the matcher. Proved-only promises that proved
    /// code answers every algebra query, so only Maude and native may.
    pub fn may_settle_matches_in_rust(self) -> bool {
        self != Self::ProvedOnly
    }

    /// The value of `--algebra-backend` that selects this backend.
    pub fn name(self) -> &'static str {
        match self {
            Self::Maude => "maude",
            Self::ProvedOnly => "proved-only",
            Self::Native => "native",
        }
    }

    pub fn validate(self) -> Result<(), String> {
        if !self.uses_maude() {
            if !cfg!(feature = "lean-unification") {
                let name = self.name();
                return Err(format!(
                    "{name} requires a build with --features lean-unification"
                ));
            }
            // The oracle compares a normal-form shortcut with Maude's reply.
            let name = "TAM_RS_VERIFY_REDUCE_NF";
            if std::env::var_os(name).is_some() {
                let backend = self.name();
                return Err(format!("{backend} is incompatible with {name}; unset it"));
            }
        }
        Ok(())
    }
}

impl std::str::FromStr for AlgebraBackend {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "maude" => Ok(Self::Maude),
            "proved-only" => Ok(Self::ProvedOnly),
            "native" => Ok(Self::Native),
            _ => Err(format!("unknown algebra backend: {value}")),
        }
    }
}

/// What a run on native or proved-only tells the user, once per theory, when its results
/// rest on a rewrite table the Lean certifier did not accept. The wording is
/// stable: tests and scripts match on it. See
/// [`crate::maude_proc::MaudeHandle::convergence_assumed`].
pub const ASSUMED_CONVERGENT_NOTICE: &str =
    "the equational theory's convergence was not certified by the proved checker; \
     results assume the user-specified equations are convergent, \
     as Maude-based Tamarin also assumes";
