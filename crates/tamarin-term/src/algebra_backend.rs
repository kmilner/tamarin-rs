//! Selection of the algebra backend: Maude, or the in-process Lean library.
//! README.md, "Algebra backends", describes the three and what each trusts.
//!
//! The backend answers the questions that reach the handle
//! ([`crate::algebra_session::AlgebraSession`]). On Maude and native the constraint
//! solver settles many algebra questions in trusted Rust first: the free
//! part of a unification in the equation store, the normal-form check, and
//! matches that need no AC or C reasoning. On proved-only it settles none of
//! them in Rust: every unification (the equation store's included), every
//! normal-form verdict and every match goes to the handle, and what Rust
//! still decides around them (the composition of the store's split, which
//! subterms are asked, shape tests, equality of canonical terms) is listed
//! in README, "What is trusted" (counted by
//! [`crate::algebra_provenance::SolverAnswer`]; see the predicates below).
//!
//! Proved-only starts no Maude process. Its unifier, matcher and normalizer
//! are Lean exports that carry whole-command theorems; a unification may
//! instead be answered with native's family where a proved export certifies
//! it. Its families of variants come from the contract export of Maude's
//! listings, whose family is complete by its theorem on a canonical table;
//! on a table the certifier did not accept it is used only after the Lean
//! certificate checker accepted it. Where the export does not answer, the
//! session stops. It
//! runs none of the Rust front ends of the Maude backend. The Rust encoding
//! of requests and replies and the C/Lean runtime boundary remain trusted
//! code.
//!
//! Native starts no Maude process either. It runs the code of the Maude
//! backend, whose Rust front ends answer most requests, and hands each
//! request that backend would send to Maude to the Lean library instead: the
//! port of Maude's unification algorithm, the matcher and normalizer
//! proved-only uses, and the contract export of Maude's variant listings.
//! Where that export does not answer a variants request, the session stops.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AlgebraBackend {
    Maude,
    ProvedOnly,
    /// The Maude backend's code with every Maude request handed to the
    /// proved Lean exports.
    Native,
}

/// The backend of a run that names none (`--algebra-backend`): native in a
/// build with `lean-unification` (a default feature), where it exists and
/// needs no Maude, and Maude in a build without it (`--no-default-features`). A handle started by a function that starts
/// Maude ([`crate::algebra_session::AlgebraSession::start`],
/// [`crate::algebra_session::MaudePool::new`]) runs on Maude in every build.
impl Default for AlgebraBackend {
    fn default() -> Self {
        if cfg!(feature = "lean-unification") {
            Self::Native
        } else {
            Self::Maude
        }
    }
}

impl AlgebraBackend {
    pub fn uses_maude(self) -> bool {
        self == Self::Maude
    }

    /// Whether trusted Rust may answer a match without asking the matcher:
    /// decide that none exists (`may_match` in
    /// `EquationStore::remove_permutations`, the head filter in front of the
    /// sources), or compute the one matcher of a problem with no AC or C
    /// symbol facing another (the solver's source and guard matchers).
    /// Proved-only promises that proved code answers every match, so only
    /// Maude and native may.
    pub fn may_settle_matches_in_rust(self) -> bool {
        self != Self::ProvedOnly
    }

    /// Whether the constraint solver may take its normal-form verdicts
    /// from the trusted Rust check `norm::nf_via_haskell`, or from any other
    /// Rust shortcut such as "a variable or a constant is normal" or "no
    /// term is non-normal without a reducible symbol". On proved-only every
    /// such verdict is the proved normalizer's reply compared with the term
    /// ([`crate::algebra_session::AlgebraSession::is_normal_form`]).
    pub fn may_decide_normal_forms_in_rust(self) -> bool {
        self != Self::ProvedOnly
    }

    /// Whether the equation store may settle a unification with its own
    /// free unifier: take its "no unifier" as a contradiction, its most
    /// general unifier as the answer when no AC or C equation is left, and
    /// its split of the request into that unifier and the AC/C equations it
    /// leaves for the backend. On proved-only the handle answers the whole
    /// request, and the split is used only where it stands for that answer
    /// ([`crate::algebra_session::AlgebraSession::certified_unify_split`]).
    pub fn may_settle_unification_in_rust(self) -> bool {
        self != Self::ProvedOnly
    }

    /// Whether the theory loader may supply variants without asking the
    /// backend: take a rule without reducible function symbols as its own
    /// only variant (`tools/rule_variants.rs` in tamarin-theory), and use
    /// the precomputed Diffie-Hellman and bilinear-pairing intruder rules as
    /// read (`intruder_variants.rs`). Proved-only asks instead: the backend's
    /// family for such a rule must be the identity, and the precomputed rules
    /// are checked once per process against the rules built from the proved
    /// variants. Maude and native take them, as upstream Tamarin does.
    pub fn may_supply_variants_in_rust(self) -> bool {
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
        if !self.uses_maude() && !cfg!(feature = "lean-unification") {
            let name = self.name();
            return Err(format!(
                "{name} requires a build with the lean-unification feature, which is on \
                 by default; this binary was built with --no-default-features"
            ));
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

/// The revision of tamarin-algebra this crate's manifest pins
/// (`Cargo.toml`, the `rev` of `tamarin-algebra-sys`). A `[patch]` or a
/// local override may link another source; [`algebra_build`] says which.
pub fn pinned_algebra_revision() -> Option<&'static str> {
    const MANIFEST: &str = include_str!("../Cargo.toml");
    let line = MANIFEST
        .lines()
        .find(|line| line.trim_start().starts_with("tamarin-algebra-sys"))?;
    let (_, rest) = line.split_once("rev = \"")?;
    let (revision, _) = rest.split_once('"')?;
    Some(revision)
}

/// What the build of the Lean library linked into this binary checked, and
/// of which source, as tamarin-algebra's build script records it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AlgebraBuild {
    /// `git:<commit>`, `git:<commit>-dirty`, or `sha256:<hex>` of the Lean
    /// manifests and roots where the source had no Git data, followed by
    /// `+toolchain:<name>` where the Lean toolchain that built it was not the
    /// one the source pins, and `+lake:<path>` where `TAMARIN_LAKE` chose the
    /// Lake binary (tamarin-algebra's `build.rs`, `source_identity`; a
    /// revision before that records neither suffix). `unknown` where the
    /// build does not say.
    pub source: &'static str,
    /// Whether the build elaborated the proof root and ran the export audit
    /// before linking the runtime (not when `TAMARIN_ALGEBRA_SKIP_PROOFS`
    /// was set). Without it nothing shows that the exports carry their
    /// theorems. `false` where the build does not say.
    pub proofs_checked: bool,
}

/// The Lean library linked into this binary, or `None` in a build without
/// `lean-unification`.
pub fn algebra_build() -> Option<AlgebraBuild> {
    #[cfg(feature = "lean-unification")]
    {
        // The constants tamarin-algebra's build script writes for the very
        // build that is linked, so no other build script has to rerun for
        // them to be current.
        Some(AlgebraBuild {
            source: tamarin_algebra_sys::LEAN_SOURCE,
            proofs_checked: tamarin_algebra_sys::PROOFS_CHECKED,
        })
    }
    #[cfg(not(feature = "lean-unification"))]
    {
        None
    }
}

impl AlgebraBuild {
    /// One line for `--version` and for the stderr of a run on native or
    /// proved-only: the source, whether it is the pinned revision where a
    /// commit says so, and whether the proofs were checked. Scripts match
    /// on `proofs checked` and `PROOFS NOT CHECKED`.
    pub fn describe(&self, pinned: Option<&str>) -> String {
        let pin = match (self.source.strip_prefix("git:"), pinned) {
            (Some(commit), Some(pinned)) if commit == pinned => "the pinned revision".to_owned(),
            (Some(_), Some(pinned)) => format!("NOT the pinned revision {pinned}"),
            (None, Some(pinned)) if self.source.starts_with("sha256:") => {
                format!("no Git data to compare with the pinned revision {pinned}")
            }
            (None, Some(pinned)) => format!("pinned revision {pinned}"),
            (_, None) => "no pinned revision".to_owned(),
        };
        let proofs = if self.proofs_checked {
            "proofs checked"
        } else if self.source == "unknown" {
            "PROOFS NOT CHECKED (the build does not say)"
        } else {
            "PROOFS NOT CHECKED"
        };
        format!("tamarin-algebra {} ({pin}), {proofs}", self.source)
    }

    /// Whether the source is exactly the pinned revision `pinned`:
    /// `git:<pinned>`, with no `-dirty`, `+toolchain:` or `+lake:` suffix.
    pub fn is_pinned(&self, pinned: Option<&str>) -> bool {
        pinned.is_some() && self.source.strip_prefix("git:") == pinned
    }

    /// Whether a user must be told even under `--quiet`: the proofs were
    /// not checked, or the source is not the pinned revision.
    pub fn is_unusual(&self, pinned: Option<&str>) -> bool {
        !self.proofs_checked || !self.is_pinned(pinned)
    }
}

/// What a run on native or proved-only tells the user, once per theory, when its results
/// rest on a rewrite table the Lean certifier did not accept. The wording is
/// stable: tests and scripts match on it. See
/// [`crate::algebra_session::AlgebraSession::convergence_assumed`].
pub const ASSUMED_CONVERGENT_NOTICE: &str =
    "the equational theory's convergence was not certified by the proved checker; \
     results assume the user-specified equations are convergent, \
     as Maude-based Tamarin also assumes";

/// What a run on native or proved-only tells the user, once per theory, when
/// the Lean refuter proved its rewrite table not convergent: a fact about the
/// equations that holds on every backend, Maude included. The wording is
/// stable: tests and scripts match on it. See
/// [`crate::algebra_session::AlgebraSession::convergence_refuted`].
pub const REFUTED_CONVERGENCE_WARNING: &str =
    "the user-specified equations are proved not convergent modulo AC: \
     some term rewrites to two irreducible terms that differ modulo AC, \
     so results rest on which rewrites the backend applies, not on the equations alone";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_manifest_pins_a_full_revision() {
        let pinned = pinned_algebra_revision().unwrap();
        assert_eq!(pinned.len(), 40, "{pinned}");
        assert!(pinned.bytes().all(|b| b.is_ascii_hexdigit()), "{pinned}");
    }

    #[test]
    fn the_build_line_names_source_pin_and_proofs() {
        let pin = "d76ec45188e28a8d4daef40565e9134ce3d0a60b";
        let build = |source, proofs_checked| AlgebraBuild {
            source,
            proofs_checked,
        };
        let pinned = build("git:d76ec45188e28a8d4daef40565e9134ce3d0a60b", true);
        assert_eq!(
            pinned.describe(Some(pin)),
            "tamarin-algebra git:d76ec45188e28a8d4daef40565e9134ce3d0a60b \
             (the pinned revision), proofs checked"
        );
        assert!(!pinned.is_unusual(Some(pin)));
        assert!(pinned.is_pinned(Some(pin)));
        assert!(!pinned.is_pinned(None));
        // Only the exact identity is the pinned revision, whether or not
        // its proofs were checked.
        assert!(build("git:d76ec45188e28a8d4daef40565e9134ce3d0a60b", false).is_pinned(Some(pin)));
        for other in [
            "git:d76ec45188e28a8d4daef40565e9134ce3d0a60b-dirty",
            "git:d76ec45188e28a8d4daef40565e9134ce3d0a60b+toolchain:leanprover--lean4---v4.37.0",
            "git:d76ec45188e28a8d4daef40565e9134ce3d0a60b+lake:/usr/bin/lake",
            "git:0000000000000000000000000000000000000000",
            "sha256:00ff",
            "unknown",
        ] {
            assert!(!build(other, true).is_pinned(Some(pin)), "{other}");
        }
        let dirty = build("git:d76ec45188e28a8d4daef40565e9134ce3d0a60b-dirty", false);
        assert_eq!(
            dirty.describe(Some(pin)),
            format!(
                "tamarin-algebra git:{pin}-dirty (NOT the pinned revision {pin}), \
                 PROOFS NOT CHECKED"
            )
        );
        assert!(dirty.is_unusual(Some(pin)));
        // A build whose proofs another Lean toolchain checked is not the
        // pinned one.
        let toolchain = build(
            "git:d76ec45188e28a8d4daef40565e9134ce3d0a60b+toolchain:leanprover--lean4---v4.37.0",
            true,
        );
        assert_eq!(
            toolchain.describe(Some(pin)),
            format!(
                "tamarin-algebra git:{pin}+toolchain:leanprover--lean4---v4.37.0 \
                 (NOT the pinned revision {pin}), proofs checked"
            )
        );
        assert!(toolchain.is_unusual(Some(pin)));
        let hashed = build("sha256:00ff", true);
        assert!(hashed
            .describe(Some(pin))
            .contains("(no Git data to compare with the pinned revision"));
        assert!(hashed.is_unusual(Some(pin)));
        // A revision of tamarin-algebra that records neither.
        let silent = build("unknown", false);
        assert_eq!(
            silent.describe(Some(pin)),
            format!(
                "tamarin-algebra unknown (pinned revision {pin}), \
                 PROOFS NOT CHECKED (the build does not say)"
            )
        );
        assert!(silent.is_unusual(Some(pin)));
    }

    #[cfg(feature = "lean-unification")]
    #[test]
    fn a_lean_build_reports_its_algebra_build() {
        let build = algebra_build().unwrap();
        assert!(
            build.source.starts_with("git:") || build.source.starts_with("sha256:"),
            "{build:?}"
        );
    }
}
