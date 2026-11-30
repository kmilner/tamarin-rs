// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Pre-computed intruder-variant rule loaders: HS `mkDhIntruderVariants` and
//! `mkBpIntruderVariants` (src/Main/TheoryLoader.hs), which parse the
//! embedded `data/intruder_variants_{dh,bp}.spthy` on every theory load.
//!
//! The committed BP file holds 75 rules, one more than
//! [`crate::intruder_rules::bp_intruder_rules`] (and `tamarin-prover
//! variants` at the pinned revision) regenerates: `minimizeIntruderRules`
//! now subsumes one `d_em` variant the file still lists.  Both provers parse
//! the committed file, so proving is unaffected.

use tamarin_parser as p;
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

/// The embedded DH intruder-variants file (HS `embedFile`).
pub const DH_INTRUDER_VARIANTS_SPTHY: &str =
    include_str!("../../../tamarin-prover/data/intruder_variants_dh.spthy");

/// The embedded BP intruder-variants file (HS `embedFile`).
pub const BP_INTRUDER_VARIANTS_SPTHY: &str =
    include_str!("../../../tamarin-prover/data/intruder_variants_bp.spthy");

/// HS `mkDhIntruderVariants` (TheoryLoader.hs); a parse error aborts, as
/// HS's `either (error . show) id` does.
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
/// The signature lets the term parser read nullary symbols such as `one`
/// as applications, not variables (`nullaryApp`, Theory/Text/Parser/Term.hs).
pub fn parse_intruder_rules(
    msig: &MaudeSig,
    ctxt_desc: &str,
    source: &str,
) -> Result<Vec<IntrRuleAC>, IntrRuleParseError> {
    let parser_rules = p::parse_intruder_rules(msig, source).map_err(|e| IntrRuleParseError {
        ctxt_desc: ctxt_desc.to_string(),
        message: e.to_string(),
    })?;

    let mut out = Vec::with_capacity(parser_rules.len());
    for r in parser_rules {
        let intr = ast_rule_to_intr_rule_ac(msig, &r).map_err(|message| IntrRuleParseError {
            ctxt_desc: ctxt_desc.to_string(),
            message,
        })?;
        out.push(intr);
    }
    Ok(out)
}

/// HS `lookupFun` (Theory/Text/Parser/Rule.hs): the first symbol of
/// `knownFuns = S.toList (funSyms msig)` whose `showFunSymName` is `f`.
fn lookup_fun(msig: &MaudeSig, f: &str) -> Result<FunSym, String> {
    msig.fun_syms
        .iter()
        .copied()
        .find(|g| show_fun_sym_name(g) == f)
        .ok_or_else(|| {
            format!(
                "Failed parsing intruder rule name: no function named '{}' found in the signature (symbols: {})",
                f,
                msig.fun_syms
                    .iter()
                    .map(show_fun_sym_name)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
}

/// HS `constrNameFunc` (Theory/Text/Parser/Rule.hs): recover the function
/// names encoded in a destructor rule name.  Splits on `'_'`, drops the
/// leading empty segment (the name starts with an underscore), then drops
/// the LEADING purely-numeric position segments (`supprPos` via
/// `readMaybe :: Maybe Int`); errors on an empty result.
///
/// The split is unconditional, so a function symbol whose own name contains
/// `'_'` decomposes into several segments that [`lookup_fun`] cannot resolve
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

/// Resolve the functions named by a parsed deduction rule (HS `intrInfo`).
pub(crate) fn ast_rule_to_intr_rule_ac(
    msig: &MaudeSig,
    r: &p::IntruderRule,
) -> Result<IntrRuleAC, String> {
    let info = match &r.name {
        p::IntruderRuleName::Constructor(name) => {
            // Constructor names conventionally have the form `_<function>` (HS `tail cname`).
            let mut chars = name.chars();
            chars.next();
            IntrRuleACInfo::ConstrRule {
                name: name.as_bytes().to_vec(),
                fun: lookup_fun(msig, chars.as_str())?,
            }
        }
        p::IntruderRuleName::Destructor { name, limit } => IntrRuleACInfo::DestrRule {
            name: name.as_bytes().to_vec(),
            remaining_applications: *limit,
            rhs_is_proper_subterm: true,
            rhs_is_constant: false,
            funs: constr_name_func(name)?
                .into_iter()
                .map(|n| lookup_fun(msig, n))
                .collect::<Result<_, _>>()?,
        },
    };
    let convert = |facts: &[p::Fact], position: &str| -> Result<Vec<LNFact>, String> {
        facts
            .iter()
            .map(|f| {
                elaborate::fact_to_lnfact(f, msig).map_err(|e| {
                    format!(
                        "{} ({} {position})",
                        e.message,
                        crate::rule::intr_rule_name_string(&info)
                    )
                })
            })
            .collect()
    };
    let prems = convert(&r.premises, "premise")?;
    let acts = convert(&r.actions, "action")?;
    let concs = convert(&r.conclusions, "conclusion")?;

    // HS `newVariables ps cs` — variables that appear in conclusions
    // but not premises.  The intruder-rule `.spthy` files don't have
    // any (all RHS vars are LHS vars), but compute it faithfully for
    // robustness.  HS reference: Theory.Model.Fact.newVariables
    // (lib/theory/src/Theory/Model/Fact.hs).
    let new_vars = crate::fact::new_variables(&prems, &concs);

    Ok(Rule::new(info, prems, concs, acts).with_new_vars(new_vars))
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
#[path = "intruder_variants_tests.rs"]
mod tests;
