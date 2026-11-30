// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Pre-computed intruder-variant rule loaders.
//!
//! HS-faithful port of `Main.TheoryLoader.mkDhIntruderVariants` and
//! `mkBpIntruderVariants` (src/Main/TheoryLoader.hs):
//!
//! ```haskell
//! dhIntruderVariantsFile :: FilePath
//! dhIntruderVariantsFile = "data/intruder_variants_dh.spthy"
//!
//! mkDhIntruderVariants :: MaudeSig -> [IntrRuleAC]
//! mkDhIntruderVariants msig =
//!     either (error . show) id $
//!         parseIntruderRules msig dhIntruderVariantsFile
//!           $(embedFile "data/intruder_variants_dh.spthy")
//! ```
//!
//! HS embeds the cached `.spthy` file via Template Haskell's `embedFile`
//! and parses it on every theory load.  We mirror that exactly with
//! `include_str!` (the Rust analog: compile-time string baking, identical
//! semantics — both fail loudly at compile time if the file is missing).
//!
//! The cached files at `data/intruder_variants_dh.spthy` (51 rules) and
//! `data/intruder_variants_bp.spthy` (75 rules) were produced by HS's
//! `Main.Mode.Intruder.run` (src/Main/Mode/Intruder.hs) — that mode
//! invokes `dhIntruderRules False`/`bpIntruderRules False` against
//! Maude and pretty-prints the result.  See [`crate::intruder_rules`]
//! for the Rust port of `dhIntruderRules`, which IS still used as a
//! regenerator (the function that PRODUCES the cache file) but is not
//! the production runtime path.
//!
//! The committed BP cache holds 75 rules, one more than the regenerator
//! emits: `minimizeIntruderRules` (IntruderRules.hs) subsumes
//! rules via the Maude-backed `equalDuplicateRuleUpToRenaming` /
//! `equalSubsetRuleUpToRenaming`, collapsing one `d_em` variant that the
//! cached file still lists, so `tamarin-prover variants` on the pinned
//! upstream tree emits 74 BP rules.  Both HS and RS parse the committed
//! 75 rules on every theory load, so the two stay byte-identical in
//! production; the divergence is confined to the regenerator.

use tamarin_parser as p;
use tamarin_term::algebra_backend::{algebra_build, pinned_algebra_revision, AlgebraBuild};
use tamarin_term::function_symbols::FunSym;
use tamarin_term::maude_sig::MaudeSig;

use crate::elaborate;
use crate::fact::LNFact;
use crate::intruder_rules::show_fun_sym_name;
use crate::rule::{IntrRuleAC, IntrRuleACInfo, Rule};

/// HS `dhIntruderVariantsFile` (TheoryLoader.hs).
pub const DH_INTRUDER_VARIANTS_FILE: &str = "data/intruder_variants_dh.spthy";

/// HS `bpIntruderVariantsFile` (TheoryLoader.hs).
pub const BP_INTRUDER_VARIANTS_FILE: &str = "data/intruder_variants_bp.spthy";

/// The DH intruder-variants spthy source, embedded at compile time
/// (HS uses `$(embedFile "data/intruder_variants_dh.spthy")` —
/// TheoryLoader.hs).
pub const DH_INTRUDER_VARIANTS_SPTHY: &str =
    include_str!("../../../tamarin-prover/data/intruder_variants_dh.spthy");

/// The BP intruder-variants spthy source, embedded at compile time
/// (HS uses `$(embedFile "data/intruder_variants_bp.spthy")` —
/// TheoryLoader.hs).
pub const BP_INTRUDER_VARIANTS_SPTHY: &str =
    include_str!("../../../tamarin-prover/data/intruder_variants_bp.spthy");

/// HS `mkDhIntruderVariants` (TheoryLoader.hs).
///
/// ```haskell
/// mkDhIntruderVariants :: MaudeSig -> [IntrRuleAC]
/// mkDhIntruderVariants msig =
///     either (error . show) id $
///         parseIntruderRules msig dhIntruderVariantsFile
///             $(embedFile "data/intruder_variants_dh.spthy")
/// ```
///
/// `either (error . show) id` ≡ `unwrap_or_else(|e| panic!("{}", e))`
/// (HS's `error . show` formats the parse error and aborts).
pub fn mk_dh_intruder_variants(msig: &MaudeSig) -> Vec<IntrRuleAC> {
    parse_intruder_rules(msig, DH_INTRUDER_VARIANTS_FILE, DH_INTRUDER_VARIANTS_SPTHY)
        .unwrap_or_else(|e| {
            panic!(
                "mk_dh_intruder_variants: parse error in {}: {}",
                DH_INTRUDER_VARIANTS_FILE, e
            )
        })
}

/// HS `mkBpIntruderVariants` (TheoryLoader.hs).
pub fn mk_bp_intruder_variants(msig: &MaudeSig) -> Vec<IntrRuleAC> {
    parse_intruder_rules(msig, BP_INTRUDER_VARIANTS_FILE, BP_INTRUDER_VARIANTS_SPTHY)
        .unwrap_or_else(|e| {
            panic!(
                "mk_bp_intruder_variants: parse error in {}: {}",
                BP_INTRUDER_VARIANTS_FILE, e
            )
        })
}

/// Error from `parse_intruder_rules`.  Includes the source file label
/// (HS `ctxtDesc` — Theory/Text/Parser/Rule.hs) for human-readable
/// diagnostics.
#[derive(Debug, Clone)]
pub struct IntrRuleParseError {
    pub ctxt_desc: String,
    pub message: String,
}

impl std::fmt::Display for IntrRuleParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.ctxt_desc, self.message)
    }
}

impl std::error::Error for IntrRuleParseError {}

/// HS `parseIntruderRules` (Theory/Text/Parser/Rule.hs):
///
/// ```haskell
/// parseIntruderRules
///     :: MaudeSig -> String -> B.ByteString -> Either ParseError [IntrRuleAC]
/// parseIntruderRules msig ctxtDesc =
///     parseString [] ctxtDesc (setState (mkStateSig msig) >> many intrRule)
///   . T.unpack . TE.decodeUtf8
/// ```
///
/// The `setState (mkStateSig msig)` step is critical: HS's term parser
/// (Theory/Text/Parser/Term.hs) dispatches bare identifiers via
/// `nullaryApp` against `funSyms maudeSig` to distinguish 0-arity NoEq
/// applications (e.g. `one`, `DH_neutral` for `dhFunSig`) from free
/// variables.  Without it, the cached DH file's
/// `[ ] --[ !KU( one ) ]-> [ !KU( one ) ]` rule (`c_one` in
/// `data/intruder_variants_dh.spthy`)
/// parses `one` as a Msg-sort variable whose !KU-action unifies with
/// every KU goal — adding a spurious `c_one` case to every source-case
/// enumeration and falsely closing branches with `SOLVED // trace found`.
/// The port's `p::parse_intruder_rules` takes `msig` for the same reason.
pub fn parse_intruder_rules(
    msig: &MaudeSig,
    ctxt_desc: &str,
    source: &str,
) -> Result<Vec<IntrRuleAC>, IntrRuleParseError> {
    let parser_rules = p::parse_intruder_rules(msig, source).map_err(|e| IntrRuleParseError {
        ctxt_desc: ctxt_desc.to_string(),
        message: e.to_string(),
    })?;

    // HS `knownFuns = S.toList (funSyms msig)`.
    let known_funs = KnownFuns::new(msig.fun_syms.iter().copied().collect());

    let mut out = Vec::with_capacity(parser_rules.len());
    for r in parser_rules {
        let intr = ast_rule_to_intr_rule_ac(&known_funs, msig, &r).map_err(|message| {
            IntrRuleParseError {
                ctxt_desc: ctxt_desc.to_string(),
                message,
            }
        })?;
        out.push(intr);
    }
    Ok(out)
}

/// HS `knownFuns = S.toList (funSyms msig)` together with a display-name
/// index over it, so [`KnownFuns::lookup`] is one `BTreeMap` probe rather
/// than a scan of the whole signature.  Every constructor name and every
/// `constr_name_func` segment of both cached files (126 rules) resolves
/// through it on each theory load.
struct KnownFuns {
    /// The symbols in `S.toList` order, kept for the not-found message.
    syms: Vec<FunSym>,
    /// `show_fun_sym_name` → the FIRST symbol of `syms` carrying that name.
    ///
    /// FIRST-wins is load-bearing, not an implementation detail: HS
    /// `lookupFun` is `find ((== f) . showFunSymName) knownFuns`, which
    /// returns the earliest match in `S.toList` order, and two DISTINCT
    /// symbols can share a `showFunSymName` — a user-defined AC symbol and a
    /// user-defined NoEq symbol may carry the same name, and `Ord FunSym`
    /// (FunctionSymbols.hs) orders `NoEq` before `AC`, so the NoEq
    /// one is the earlier.  An `insert` loop would let the later symbol win
    /// and silently change which `FunSym` lands in the rule info.
    by_name: std::collections::BTreeMap<std::borrow::Cow<'static, str>, FunSym>,
}

impl KnownFuns {
    /// `syms` must already be in `S.toList` order — `MaudeSig::fun_syms` is a
    /// `BTreeSet`, so iterating it is exactly that order.
    fn new(syms: Vec<FunSym>) -> KnownFuns {
        let mut by_name = std::collections::BTreeMap::new();
        for f in &syms {
            // `or_insert`, never `insert`: the first symbol carrying a name
            // is the one HS's `find` returns.
            by_name.entry(show_fun_sym_name(f)).or_insert(*f);
        }
        KnownFuns { syms, by_name }
    }

    /// HS `lookupFun` (Theory/Text/Parser/Rule.hs): resolve a plain function
    /// name against the signature's known symbols (`S.toList (funSyms msig)`)
    /// by `showFunSymName` equality.
    fn lookup(&self, f: &str) -> Result<FunSym, String> {
        self.by_name.get(f).copied().ok_or_else(|| {
            format!(
                "Failed parsing intruder rule name: no function named '{}' found in the signature (symbols: {})",
                f,
                self.syms
                    .iter()
                    .map(show_fun_sym_name)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
    }
}

/// HS `constrNameFunc` (Theory/Text/Parser/Rule.hs): recover the function
/// names encoded in a destructor rule name.  Splits on `'_'`, drops the
/// leading empty segment (the name starts with an underscore), then drops
/// the LEADING purely-numeric position segments (`supprPos` via
/// `readMaybe :: Maybe Int`); errors on an empty result.
///
/// The split is unconditional, so a function symbol whose own name contains
/// `'_'` decomposes into several segments that [`KnownFuns::lookup`] cannot resolve
/// — see the FIXME beside `name_decompose` in Theory/Text/Parser/Rule.hs
/// ("there can be underscores in the name of a function").  Dormant for the
/// two cached files, which only name builtin DH/BP symbols.
fn constr_name_func(name: &str) -> Result<Vec<&str>, String> {
    // `tail . T.split (== '_')`, then `supprPos` (remove position
    // information from the rule name).
    let names: Vec<&str> = name
        .split('_')
        .skip(1)
        .skip_while(|seg| seg.parse::<i64>().is_ok())
        .collect();
    if names.is_empty() {
        return Err("Failed parsing intruder rule name: empty name".to_string());
    }
    Ok(names)
}

/// HS `intrRule` (Theory/Text/Parser/Rule.hs):
///
/// ```haskell
/// intrRule :: Parser IntrRuleAC
/// intrRule = do
///     (name, info)  <- try (symbol "rule" *> moduloAC *> intrInfo <* colon)
///     (ps,as,cs,[]) <- genericRule msgvar nodevar
///     return $ Rule info ps cs as (newVariables ps cs)
///   where
///     intrInfo = do
///         name  <- identifier
///         limit <- option 0 natural
///         msig  <- sig <$> getState
///         let knownFuns = S.toList (funSyms msig)
///         case name of
///           'c':cname -> return (cname, ConstrRule (BC.pack cname)
///                                         (lookupFun knownFuns $ tail cname))
///           'd':dname -> return (dname, DestrRule (BC.pack dname)
///                                         (fromIntegral limit) True False
///                                         (map (lookupFun knownFuns) (constrNameFunc dname)))
/// ```
///
/// The first character of the parsed name (`c` or `d`) is the rule-kind
/// dispatch; the REMAINING name string is what goes into the `Vec<u8>`
/// (e.g. `c_exp` → `ConstrRule "_exp" (NoEq expSym)`, `d_exp` →
/// `DestrRule "_exp" 0 True False [NoEq expSym]`).  The attached function
/// symbols are resolved against the signature: constructors via the name
/// after the underscore (`tail cname`), destructors via `constrNameFunc`
/// (split on `'_'`, position segments stripped).
///
/// `option 0 natural` defaults `limit` to 0.  The cached `.spthy` files
/// never emit a non-zero limit (they're produced by the canonical HS
/// generator which doesn't print one), so we always see limit=0 here.
/// (Note: this port's `parse_intruder_rules` — parser.rs `parse_rule_ac`
/// — does not even read a trailing natural limit; it expects `:` after
/// the rule attributes.  A hand-written intruder rule carrying an
/// explicit limit would therefore be rejected here, whereas HS's
/// `option 0 natural` would accept it.  This is a latent, unexercised
/// parser-side divergence — the cached corpus never hits it.)
///
/// `True False` are HS hard-codes — see the FIXME in
/// Theory/Text/Parser/Rule.hs ("Currently we (wrongly) always assume
/// that we have a subterm rule").  Subterm=True / constant=False.
fn ast_rule_to_intr_rule_ac(
    known_funs: &KnownFuns,
    msig: &MaudeSig,
    r: &p::Rule,
) -> Result<IntrRuleAC, String> {
    // HS `intrInfo` rejects non-c/d-prefixed names.  Mirror that here.
    let bytes = r.name.as_bytes();
    if bytes.is_empty() {
        return Err("empty intruder rule name".to_string());
    }
    let (kind, rest) = (bytes[0], &bytes[1..]);
    let info: IntrRuleACInfo = match kind {
        b'c' => {
            // `lookupFun knownFuns $ tail cname` — cname is `_<fun>`, so
            // `tail` strips the leading underscore.
            let cname = &r.name[1..];
            let f = known_funs.lookup(cname.get(1..).unwrap_or(""))?;
            IntrRuleACInfo::ConstrRule {
                name: rest.to_vec(),
                fun: f,
            }
        }
        b'd' => {
            let dname = &r.name[1..];
            let funs = constr_name_func(dname)?
                .into_iter()
                .map(|n| known_funs.lookup(n))
                .collect::<Result<Vec<_>, _>>()?;
            IntrRuleACInfo::DestrRule {
                name: rest.to_vec(),
                // HS `fromIntegral limit` where `limit <- option 0 natural`.
                // The cached files never specify a limit; we always see 0.
                remaining_applications: 0,
                // HS hard-codes `True False` (subterm, constant).
                rhs_is_proper_subterm: true,
                rhs_is_constant: false,
                funs,
            }
        }
        _ => {
            return Err(format!(
                "invalid intruder rule name '{}': must start with `c` (constructor) \
             or `d` (destructor)",
                r.name
            ))
        }
    };

    // HS `genericRule msgvar nodevar` returns `(ps, as, cs, [])`.
    // The restrictions, variants, and left/right fields are all empty for
    // intruder rules.  Surface them as elaboration errors if present
    // (defensive).
    if !r.embedded_restrictions.is_empty() {
        return Err(format!(
            "intruder rule {} unexpectedly has embedded restrictions",
            r.name
        ));
    }
    if !r.variants.is_empty() {
        return Err(format!(
            "intruder rule {} unexpectedly has variants",
            r.name
        ));
    }
    if r.left_right.is_some() {
        return Err(format!(
            "intruder rule {} unexpectedly has left/right halves",
            r.name
        ));
    }

    // Convert facts via the existing AST→LNFact path.  `fact_to_lnfact`
    // already handles the `KU`/`KD`/etc. tag mapping
    // (`elaborate::fact_to_lnfact`).
    let prems: Vec<LNFact> = r
        .premises
        .iter()
        .map(|f| {
            elaborate::fact_to_lnfact(f, msig)
                .map_err(|e| format!("intruder rule {}: premise: {}", r.name, e.message))
        })
        .collect::<Result<_, _>>()?;
    let acts: Vec<LNFact> = r
        .actions
        .iter()
        .map(|f| {
            elaborate::fact_to_lnfact(f, msig)
                .map_err(|e| format!("intruder rule {}: action: {}", r.name, e.message))
        })
        .collect::<Result<_, _>>()?;
    let concs: Vec<LNFact> = r
        .conclusions
        .iter()
        .map(|f| {
            elaborate::fact_to_lnfact(f, msig)
                .map_err(|e| format!("intruder rule {}: conclusion: {}", r.name, e.message))
        })
        .collect::<Result<_, _>>()?;

    // HS `newVariables ps cs` — variables that appear in conclusions
    // but not premises.  The intruder-rule `.spthy` files don't have
    // any (all RHS vars are LHS vars), but compute it faithfully for
    // robustness.  HS reference: Theory.Model.Fact.newVariables
    // (lib/theory/src/Theory/Model/Fact.hs).
    let new_vars = crate::fact::new_variables(&prems, &concs);

    Ok(Rule::new(info, prems, concs, acts).with_new_vars(new_vars))
}

/// Elaborate one top-level `rule (modulo AC)` parsed in an ordinary theory.
pub(crate) fn intr_rule_from_ast(msig: &MaudeSig, r: &p::Rule) -> Result<IntrRuleAC, String> {
    let known_funs = KnownFuns::new(msig.fun_syms.iter().copied().collect());
    ast_rule_to_intr_rule_ac(&known_funs, msig, r)
}

// =============================================================================
// The precomputed rules on proved-only
// =============================================================================

/// One of the two files of precomputed intruder rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntruderVariantsFile {
    Dh,
    Bp,
}

impl IntruderVariantsFile {
    pub fn path(self) -> &'static str {
        match self {
            Self::Dh => DH_INTRUDER_VARIANTS_FILE,
            Self::Bp => BP_INTRUDER_VARIANTS_FILE,
        }
    }

    /// The text of the file the binary embeds.
    pub fn text(self) -> &'static str {
        match self {
            Self::Dh => DH_INTRUDER_VARIANTS_SPTHY,
            Self::Bp => BP_INTRUDER_VARIANTS_SPTHY,
        }
    }

    /// The signature the file was generated on (HS `Main.Mode.Intruder`).
    fn signature(self) -> MaudeSig {
        match self {
            Self::Dh => tamarin_term::maude_sig::dh_maude_sig(),
            Self::Bp => tamarin_term::maude_sig::bp_maude_sig(),
        }
    }

    /// The SHA-256 digest of the text that the build's certificate is for
    /// ([`CERTIFIED_DH_SHA256`], [`CERTIFIED_BP_SHA256`]).
    pub fn certified_digest(self) -> [u8; 32] {
        match self {
            Self::Dh => CERTIFIED_DH_SHA256,
            Self::Bp => CERTIFIED_BP_SHA256,
        }
    }

    /// The SHA-256 digest of the embedded text, computed by the compiler.
    pub fn embedded_digest(self) -> [u8; 32] {
        match self {
            Self::Dh => EMBEDDED_DH_SHA256,
            Self::Bp => EMBEDDED_BP_SHA256,
        }
    }

    /// The embedded text is the text the build's certificate is for: a
    /// constant of the compilation.
    pub fn embedded_text_is_certified(self) -> bool {
        match self {
            Self::Dh => EMBEDDED_DH_IS_CERTIFIED,
            Self::Bp => EMBEDDED_BP_IS_CERTIFIED,
        }
    }

    /// The rules of the embedded text read with the file's own signature,
    /// once per process: the rules the certification test certifies.
    pub fn fixed_reading(self) -> &'static [IntrRuleAC] {
        static DH: std::sync::OnceLock<Vec<IntrRuleAC>> = std::sync::OnceLock::new();
        static BP: std::sync::OnceLock<Vec<IntrRuleAC>> = std::sync::OnceLock::new();
        match self {
            Self::Dh => DH.get_or_init(|| mk_dh_intruder_variants(&self.signature())),
            Self::Bp => BP.get_or_init(|| mk_bp_intruder_variants(&self.signature())),
        }
    }
}

#[path = "intruder_variants_sha256.rs"]
mod sha256;

/// The SHA-256 digest of `data/intruder_variants_dh.spthy` that the build's
/// certificate is for: the test
/// `the_precomputed_intruder_rules_are_certified_by_the_proved_variants`
/// (`crates/tamarin-prover/tests/native_backend.rs`) runs
/// [`certify_intruder_variant_rules`] on the embedded text read with the
/// file's own signature, and checks that the text has this digest. Change it
/// only together with the file, once that test passes on the new text
/// (`sha256sum` prints it). The certificate is that test's run with the
/// revision of tamarin-algebra the manifest pins, so a run takes it only
/// with that revision linked ([`intruder_rules_route_with`]); a change of
/// the pin is certified by the test passing on the new revision.
pub const CERTIFIED_DH_SHA256: [u8; 32] =
    sha256::from_hex("8537fb35eef8383f180deee373c7f33c9b872039ab3bdfeeffe3dd155bbfbec5");

/// The same for `data/intruder_variants_bp.spthy`.
pub const CERTIFIED_BP_SHA256: [u8; 32] =
    sha256::from_hex("e6dfe9641a29956e7309893181aa8bc2f64cb68b43133a73af98075e6b49ba97");

const EMBEDDED_DH_SHA256: [u8; 32] = sha256::sha256(DH_INTRUDER_VARIANTS_SPTHY.as_bytes());
const EMBEDDED_BP_SHA256: [u8; 32] = sha256::sha256(BP_INTRUDER_VARIANTS_SPTHY.as_bytes());
const EMBEDDED_DH_IS_CERTIFIED: bool = sha256::same(&EMBEDDED_DH_SHA256, &CERTIFIED_DH_SHA256);
const EMBEDDED_BP_IS_CERTIFIED: bool = sha256::same(&EMBEDDED_BP_SHA256, &CERTIFIED_BP_SHA256);

/// The digest of `text`, in lowercase hexadecimal.
pub fn sha256_hex(text: &str) -> String {
    sha256::to_hex(&sha256::sha256(text.as_bytes()))
}

/// What [`certify_intruder_variant_rules`] compared.
#[derive(Debug, Clone)]
pub struct IntruderVariantsCertificate {
    /// The rules built from the proved variants
    /// ([`crate::intruder_rules::intruder_rule_candidates`]).
    pub candidates: usize,
    /// Of those, the ones that are a rule of the file up to renaming, that a
    /// rule of the file makes redundant, and the double-premise rules HS
    /// `minimizeIntruderRules` drops.
    pub equal: usize,
    pub subsumed: usize,
    pub double_premise: usize,
    /// The algebra answers of the proved-only session that built the rules.
    pub provenance: tamarin_term::algebra_provenance::ProvenanceSnapshot,
    /// The families of variants the contract export of Maude's listings
    /// gave that session, without the certificate checker.
    pub proved_listings: u64,
}

/// Check the precomputed rules `rules` of `file` against the rules built from
/// the proved variants, in a proved-only session of its own on the file's
/// signature: the variants of the generator's destructor rules (four
/// queries: `exp` and `inv` for Diffie-Hellman, `pmult` and `em` for
/// bilinear pairing) and the normal forms come from that session, which
/// answers through the proved exports alone, with their default settings
/// whatever the environment selects for the theory's own session.
///
/// Every rule of the file must be one of the built rules up to renaming,
/// and every built rule must be a rule of the file up to renaming, be made
/// redundant by one (`equalSubsetRuleUpToRenaming`'s sense), or be a
/// double-premise rule. The comparison of rules is trusted Rust over the
/// proved matcher's answers; so is the construction of the rules from the
/// variants, as in the `variants` subcommand. Every answer of the session
/// must have come from a proved export with no premise (`Origin::Proved`):
/// an answer that rests on the convergence premise, or that Rust composed
/// from proved kernels, fails the check. A refusal is an error that names
/// the rule, or the answers that were not proved.
pub fn certify_intruder_variant_rules(
    file: IntruderVariantsFile,
    rules: &[IntrRuleAC],
) -> Result<IntruderVariantsCertificate, tamarin_term::maude_proc::MaudeError> {
    certify(file, rules).map_err(CertifyFailure::into_error)
}

/// Why [`certify_intruder_variant_rules`] did not accept a file.
enum CertifyFailure {
    /// The rules were compared and are not the ones built from the proved
    /// variants, or the answers they were compared with were not all
    /// proved. The same rules get the same verdict again.
    Refused(tamarin_term::maude_proc::MaudeError),
    /// The session did not answer: a backend error, a bound that ran out,
    /// or a cancellation. Nothing was decided about the rules.
    Unanswered(tamarin_term::maude_proc::MaudeError),
}

impl CertifyFailure {
    fn into_error(self) -> tamarin_term::maude_proc::MaudeError {
        match self {
            Self::Refused(error) | Self::Unanswered(error) => error,
        }
    }
}

impl From<tamarin_term::maude_proc::MaudeError> for CertifyFailure {
    fn from(error: tamarin_term::maude_proc::MaudeError) -> Self {
        Self::Unanswered(error)
    }
}

fn certify(
    file: IntruderVariantsFile,
    rules: &[IntrRuleAC],
) -> Result<IntruderVariantsCertificate, CertifyFailure> {
    use crate::intruder_rules::{
        intruder_rule_candidates, intruder_rule_subsumes, is_double_premise_intruder_rule,
        same_intruder_rule_up_to_renaming,
    };
    use tamarin_term::maude_proc::{MaudeError, MaudeHandle};
    let maude = MaudeHandle::start_for_tamarin_theory(
        "",
        file.signature(),
        tamarin_term::algebra_backend::AlgebraBackend::ProvedOnly,
        Default::default(),
    )?
    .with_default_settings();
    let candidates = intruder_rule_candidates(file == IntruderVariantsFile::Bp, &maude)?;
    let refuse = |what: String| {
        CertifyFailure::Refused(MaudeError::Other(format!(
            "the precomputed intruder rules in {} are not certified by the proved variants: {what}; \
             proved-only does not use them",
            file.path()
        )))
    };
    let pretty = |rule: &IntrRuleAC| {
        crate::pretty_formula::pretty_intruder_variants(std::slice::from_ref(rule))
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    };
    // Renaming keeps a rule's erased facts, so only rules with equal ones
    // are compared.
    let (candidate_facts, rule_facts) = (erased_facts(&candidates), erased_facts(rules));
    let mut matched = vec![false; candidates.len()];
    for (index, rule) in rules.iter().enumerate() {
        let mut found = false;
        for (c, candidate) in candidates.iter().enumerate() {
            if candidate.info == rule.info
                && candidate_facts[c] == rule_facts[index]
                && same_intruder_rule_up_to_renaming(&maude, candidate, rule)?
            {
                matched[c] = true;
                found = true;
                break;
            }
        }
        if !found {
            return Err(refuse(format!(
                "its rule {} (`{}`) is not built from the proved variants",
                index + 1,
                pretty(rule)
            )));
        }
    }
    let (mut equal, mut subsumed, mut double_premise) = (0, 0, 0);
    'candidates: for (c, candidate) in candidates.iter().enumerate() {
        if matched[c] {
            equal += 1;
            continue;
        }
        for (r, rule) in rules.iter().enumerate() {
            if candidate.info == rule.info
                && candidate_facts[c] == rule_facts[r]
                && same_intruder_rule_up_to_renaming(&maude, candidate, rule)?
            {
                equal += 1;
                continue 'candidates;
            }
        }
        for (r, rule) in rules.iter().enumerate() {
            let conclusions = rule.premises.len()..rule.premises.len() + rule.conclusions.len();
            let candidate_conclusions =
                candidate.premises.len()..candidate.premises.len() + candidate.conclusions.len();
            if rule_facts[r].get(conclusions) == candidate_facts[c].get(candidate_conclusions)
                && intruder_rule_subsumes(&maude, rule, candidate)?
            {
                subsumed += 1;
                continue 'candidates;
            }
        }
        if is_double_premise_intruder_rule(candidate) {
            double_premise += 1;
            continue;
        }
        return Err(refuse(format!(
            "it lacks the rule `{}` built from the proved variants",
            pretty(candidate)
        )));
    }
    maude.check_backend_status()?;
    let provenance = maude.provenance();
    let unproved = answers_not_proved(&provenance);
    if !unproved.is_empty() {
        return Err(refuse(format!(
            "the session that built the rules answered {} without a proved export alone",
            unproved.join(", ")
        )));
    }
    Ok(IntruderVariantsCertificate {
        candidates: candidates.len(),
        equal,
        subsumed,
        double_premise,
        provenance,
        proved_listings: maude.variant_route_count(
            tamarin_term::algebra_provenance::VariantRoute::ProvedMaudeListing,
        ),
    })
}

/// The commands of `provenance` some of whose answers, fresh or from a memo,
/// did not come from a proved export alone, each with their number; empty
/// where every answer is `Origin::Proved`.
pub fn answers_not_proved(
    provenance: &tamarin_term::algebra_provenance::ProvenanceSnapshot,
) -> Vec<String> {
    use tamarin_term::algebra_provenance::{Command, Origin};
    [
        (Command::Unify, "unify"),
        (Command::Match, "match"),
        (Command::Reduce, "reduce"),
        (Command::Variants, "variants"),
    ]
    .into_iter()
    .filter_map(|(command, name)| {
        let proved =
            provenance.fresh(command, Origin::Proved) + provenance.cached(command, Origin::Proved);
        let others = provenance.total(command) - proved;
        (others != 0).then(|| format!("{others} {name} requests"))
    })
    .collect()
}

/// Each rule's premises, conclusions and actions, in this order, with every
/// variable replaced by one of its sort: equal for two rules that are equal
/// up to renaming.
fn erased_facts(
    rules: &[IntrRuleAC],
) -> Vec<Vec<(crate::fact::FactTag, Vec<tamarin_term::lterm::LNTerm>)>> {
    use tamarin_term::lterm::{frees, LVar};
    use tamarin_term::subst::{apply_vterm, Subst};
    rules
        .iter()
        .map(|rule| {
            rule.premises
                .iter()
                .chain(&rule.conclusions)
                .chain(&rule.actions)
                .map(|fact| {
                    let terms = fact
                        .terms
                        .iter()
                        .map(|term| {
                            let erase: Subst<_, _> =
                                Subst::from_list(frees(term).into_iter().map(|v| {
                                    (v, tamarin_term::vterm::var_term(LVar::new("_", v.sort, 0)))
                                }));
                            apply_vterm(&erase, term.clone())
                        })
                        .collect();
                    (fact.tag, terms)
                })
                .collect()
        })
        .collect()
}

/// The verdicts of [`certify_intruder_variant_rules`] in this process, by
/// file and by the rules read from it (the parse depends on the theory's
/// signature, so a theory whose signature reads the file differently gets a
/// verdict of its own). Only an acceptance and a refusal are kept: the
/// session answers through the proved exports with their default settings,
/// whose bounds are functions of the request, so the same rules get the same
/// verdict again, in batch and in interactive mode alike. A check the
/// session did not answer (cancelled, interrupted, out of a bound, or a
/// backend error) leaves no verdict and is asked again.
type Verdicts = Vec<(IntruderVariantsFile, Vec<IntrRuleAC>, Result<(), String>)>;
static CERTIFIED: std::sync::Mutex<Verdicts> = std::sync::Mutex::new(Vec::new());

/// How proved-only came to use a reading of a precomputed file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntruderRulesRoute {
    /// The linked Lean library is the pinned revision, the embedded text is
    /// the one the build's certificate is for, and the theory's signature
    /// reads it as the file's own signature does: the rules are the ones the
    /// certification test certified, with the library it ran on.
    BuildCertificate,
    /// [`certify_intruder_variant_rules`] ran in this process.
    RunTime,
}

/// The route proved-only takes for the reading `rules` of `file` with the
/// Lean library this binary links ([`intruder_rules_route_with`]).
pub fn intruder_rules_route(
    file: IntruderVariantsFile,
    rules: &[IntrRuleAC],
) -> IntruderRulesRoute {
    intruder_rules_route_with(file, rules, algebra_build())
}

/// The route proved-only takes for the reading `rules` of `file` with the
/// Lean library `library` linked: the build's certificate where `library`
/// is exactly the revision the manifest pins ([`AlgebraBuild::is_pinned`]:
/// not `-dirty`, without a `+toolchain:` or `+lake:` suffix), the embedded
/// text is the certified one, and `rules` is the reading of it with the
/// file's own signature; else certification at run time.
///
/// The certification test runs on the pinned revision, so the certificate
/// says what that revision's proved export gives. Another build of the
/// library may give other variants, and its run certifies the file again.
pub fn intruder_rules_route_with(
    file: IntruderVariantsFile,
    rules: &[IntrRuleAC],
    library: Option<AlgebraBuild>,
) -> IntruderRulesRoute {
    if is_pinned_library(library)
        && file.embedded_text_is_certified()
        && rules == file.fixed_reading()
    {
        IntruderRulesRoute::BuildCertificate
    } else {
        IntruderRulesRoute::RunTime
    }
}

/// `library` is exactly the revision of tamarin-algebra the manifest pins.
fn is_pinned_library(library: Option<AlgebraBuild>) -> bool {
    library.is_some_and(|library| library.is_pinned(pinned_algebra_revision()))
}

/// The precomputed rules `rules` of `file` may be used on `backend`: always
/// on Maude and native, which read them as upstream Tamarin does, and on
/// proved-only once they are certified. Where the linked Lean library is the
/// pinned revision, the embedded text is the one the build's certificate is
/// for and the theory's signature reads it as the file's own signature does,
/// the rules are the ones the certification test certified, and are used
/// without a check
/// ([`IntruderRulesRoute::BuildCertificate`]); any other reading is checked
/// by [`certify_intruder_variant_rules`]. Either runs once per process for
/// each file and reading of it.
pub(crate) fn require_certified(
    file: IntruderVariantsFile,
    rules: &[IntrRuleAC],
    backend: tamarin_term::algebra_backend::AlgebraBackend,
) -> Result<(), tamarin_term::maude_proc::MaudeError> {
    use tamarin_term::maude_proc::MaudeError;
    if backend.may_supply_variants_in_rust() {
        return Ok(());
    }
    // Held through the check: concurrent theory loads wait for the one
    // verdict instead of repeating it.
    let mut verdicts = CERTIFIED
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some((_, _, verdict)) = verdicts
        .iter()
        .find(|(seen, read, _)| *seen == file && read.as_slice() == rules)
    {
        return verdict.clone().map_err(MaudeError::Other);
    }
    let started = std::time::Instant::now();
    let trace = tamarin_utils::env_gate!("TAM_DBG_VARIANTS")
        || tamarin_utils::env_gate!("TAM_MAUDE_CACHE_STATS");
    let library = algebra_build();
    if intruder_rules_route_with(file, rules, library) == IntruderRulesRoute::BuildCertificate {
        if trace {
            eprintln!(
                "[INTRUDER_RULES] {}: taken on the build's certificate (embedded text sha256 {}, \
                 read as its own signature reads it, tamarin-algebra the pinned revision; \
                 checked in {} us)",
                file.path(),
                sha256::to_hex(&file.embedded_digest()),
                started.elapsed().as_micros()
            );
        }
        verdicts.push((file, rules.to_vec(), Ok(())));
        return Ok(());
    }
    if trace {
        let why = if !is_pinned_library(library) {
            "the linked tamarin-algebra is not the pinned revision"
        } else if !file.embedded_text_is_certified() {
            "the embedded text is not the one the build's certificate is for"
        } else {
            "the theory's signature reads the file differently"
        };
        eprintln!(
            "[INTRUDER_RULES] {}: certified at run time ({why})",
            file.path()
        );
    }
    let verdict = match certify(file, rules) {
        Err(CertifyFailure::Unanswered(error)) => return Err(error),
        Ok(certificate) => {
            if tamarin_utils::env_gate!("TAM_DBG_VARIANTS") {
                eprintln!(
                    "[variants] {} certified in {} ms: {} rules, {certificate:?}",
                    file.path(),
                    started.elapsed().as_millis(),
                    rules.len()
                );
            }
            Ok(())
        }
        Err(CertifyFailure::Refused(error)) => Err(error.to_string()),
    };
    verdicts.push((file, rules.to_vec(), verdict.clone()));
    verdict.map_err(MaudeError::Other)
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
#[path = "intruder_variants_tests.rs"]
mod tests;
