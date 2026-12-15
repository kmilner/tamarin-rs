//! Plan: the Lean names of user functions, which the trace replays and the
//! proof logs use.
//! Mirror Tamarin.Elab.planRenames (DSL/BuiltinNameConflicts.lean).
//! A user function sharing a builtin's name is renamed only when its
//! builtin is absent and it occurs in a non-builtin equation.
use std::collections::{BTreeMap, BTreeSet};
use tamarin_parser::IncludedFile;
use tamarin_term::builtin::{
    asym_enc_rules, reveal_signature_rules, signature_rules, sym_enc_rules,
};
use tamarin_term::function_symbols::FunSym;
use tamarin_term::lterm::{LNTerm, LVar};
use tamarin_term::subterm_rule::CtxtStRule;
use tamarin_term::term::Term;
use tamarin_term::vterm::Lit;
use tamarin_theory::theory::Theory;

fn candidate(theory: &Theory, name: &str) -> bool {
    let providers: &[&str] = match name {
        "senc" | "sdec" => &["symmetric-encryption", "dest-symmetric-encryption"],
        "aenc" | "adec" => &["asymmetric-encryption", "dest-asymmetric-encryption"],
        "sign" | "verify" => &["signing", "dest-signing"],
        "revealSign" | "revealVerify" | "getMessage" => &["revealing-signing"],
        "exp" | "mult" | "inv" => &["diffie-hellman", "bilinear-pairing"],
        "pmult" | "em" => &["bilinear-pairing"],
        _ => return false,
    };
    !providers.iter().any(|p| theory.has_signature_builtin(p))
}

/// Compare the equations modulo variable names, ignoring declaration flags
/// and the choice of subterm positions, as the reader does before elaboration.
fn same_equation(a: &CtxtStRule, b: &CtxtStRule) -> bool {
    fn same(a: &LNTerm, b: &LNTerm, vars: &mut Vec<(LVar, LVar)>) -> bool {
        match (a, b) {
            (Term::Lit(Lit::Var(x)), Term::Lit(Lit::Var(y))) => {
                if let Some(pair) = vars.iter().find(|(u, v)| u == x || v == y) {
                    *pair == (*x, *y)
                } else {
                    vars.push((*x, *y));
                    true
                }
            }
            (Term::App(FunSym::NoEq(f), xs), Term::App(FunSym::NoEq(g), ys)) => {
                f.name == g.name
                    && xs.len() == ys.len()
                    && xs.iter().zip(ys.iter()).all(|(x, y)| same(x, y, vars))
            }
            _ => false,
        }
    }
    let mut vars = Vec::new();
    same(&a.lhs, &b.lhs, &mut vars) && same(&a.rhs.term, &b.rhs.term, &mut vars)
}

pub(super) fn renames(
    theory: &Theory,
    source: &str,
    includes: &[IncludedFile],
) -> BTreeMap<String, String> {
    let candidates: BTreeSet<_> = theory
        .function_typing_infos()
        .filter_map(|info| std::str::from_utf8(info.sym.name()).ok())
        .filter(|f| candidate(theory, f))
        .collect();
    if candidates.is_empty() {
        return BTreeMap::new();
    }

    let builtins = [
        sym_enc_rules(),
        asym_enc_rules(),
        signature_rules(),
        reveal_signature_rules(),
    ];
    let equations: Vec<_> = theory
        .signature
        .st_rules
        .iter()
        .filter(|r| !builtins.iter().flatten().any(|b| same_equation(r, b)))
        .collect();

    // Lean reserves words (including those in comments) in the root
    // syntax from `theory` through `end`, and in each full active include.
    let mut root = tamarin_parser::lexer::Lexer::new(source);
    root.skip_ws();
    let words: BTreeSet<_> = std::iter::once(root.rest())
        .chain(includes.iter().map(|f| f.text.as_str()))
        .flat_map(|text| text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')))
        .map(|s| s.trim_start_matches(|c: char| c.is_ascii_digit()))
        .collect();
    let mut result = BTreeMap::new();
    for f in candidates {
        let matches = |sym: &FunSym| matches!(sym, FunSym::NoEq(s) if s.name == f.as_bytes());
        if equations
            .iter()
            .any(|e| e.lhs.any_fun_sym(matches) || e.rhs.term.any_fun_sym(matches))
        {
            let mut name = format!("{f}_u");
            while words.contains(name.as_str()) || result.values().any(|used| used == &name) {
                name.push_str("_u");
            }
            result.insert(f.to_owned(), name);
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mapping(items: &str) -> BTreeMap<String, String> {
        let src = format!("theory Test begin\n{items}\nend");
        let parsed = tamarin_parser::parse_theory(&src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        renames(&theory, &src, &[])
    }

    #[test]
    fn user_equations_rename_only_clashes_and_avoid_words() {
        let names = mapping(
            "functions: verify/4, box/2, sign/1, true/0\n\
            equations: verify(k, n, a, box(a, p)) = true\n\
            /* verify_u */",
        );
        assert_eq!(
            names,
            BTreeMap::from([("verify".into(), "verify_u_u".into())])
        );
    }

    #[test]
    fn builtins_and_their_equations_keep_their_names() {
        assert!(
            mapping("builtins: signing\nfunctions: test/1\nequations: test(sign(x,k)) = x")
                .is_empty()
        );
        let declarations = "functions: sdec/2, senc/2\nequations:";
        assert!(mapping(&format!("{declarations} sdec(senc(msg,k),k) = msg")).is_empty());
        assert_eq!(
            mapping(&format!("{declarations} sdec(senc(msg,k),msg) = msg")).len(),
            2
        );
    }
}
