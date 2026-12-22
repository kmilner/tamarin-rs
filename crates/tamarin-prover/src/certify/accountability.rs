//! Prepare and plan: the model of an accountability theory. The Lean DSL
//! reads multiset rewriting. For an accountability theory the certificate
//! concerns the generated trace obligations, including attacks: the module
//! embeds their translation, and each claim names its obligation.
use sha2::{Digest, Sha256};
use tamarin_parser::IncludedFile;
use tamarin_theory::pretty_theory::{pretty_open_theory, pretty_theory_items, ItemPrinters};
use tamarin_theory::theory::{Theory, TheoryItem, TranslationElement};

/// Render the translation which the prover actually used. The open rule
/// printer uses the E rule before closing and adding automatic source labels.
/// Keep proof skeletons and accountability declarations out of this model.
fn trace_model(theory: &Theory) -> Result<String, String> {
    let signature = Theory::new(&theory.name, theory.signature.clone());
    // Tamarin prints an internal constructor attribute not in the spthy grammar.
    let header = pretty_open_theory(&signature).replace("[private,constructor", "[private");
    let start = header.strip_suffix("\n\nend").ok_or("missing MSR header")?;
    let items = pretty_theory_items(
        &theory.items,
        &ItemPrinters {
            rule: &|r| tamarin_theory::rule::pretty_open_proto_rule(r).render(),
            proof: &|_| String::new(),
            translation: &|_| String::new(),
            in_file: &theory.in_file,
            open_formulas: true,
        },
    );
    Ok(format!("{start}\n\n{}\n\nend\n", items.join("\n\n")))
}

pub(super) fn translated(theory: &Theory) -> bool {
    theory.items.iter().any(|item| {
        matches!(
            item,
            TheoryItem::Translation(
                TranslationElement::AccLemma(_) | TranslationElement::CaseTest(_)
            )
        )
    })
}

pub(super) fn embed(
    theory: &Theory,
    src: &str,
    flags: &[&str],
    includes: &[IncludedFile],
    restrictions: super::Restrictions,
) -> Result<String, String> {
    if !translated(theory) {
        return super::model::embed(src, flags, includes, restrictions);
    }

    let text = trace_model(theory)?;
    let module = super::model::embed(&text, &[], &[], restrictions)?;
    let digest = Sha256::digest(src.as_bytes());
    Ok(format!(
        "-- These statements concern the translated MSR trace obligations only.\n\
         -- Accountability and the RP condition remain unproved.\n\
         -- SHA-256 of the parsed root text: {digest:x}\n{module}"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn translation_preserves_all_trace_obligations_and_restrictions() {
        let src = r#"theory T begin
functions: f/1 [private]
rule R: [] --[ Flag($p), Corrupted($p) ]-> [Out(f($p))]
restriction NoFlag: "not Ex p #i. Flag(p) @i"
test Blame: "Ex #i. Flag(p) @i"
lemma audit: Blame accounts for "not Ex p #i. Flag(p) @i"
end"#;
        let parse = |s| {
            let parsed = tamarin_parser::parse_theory(s, &[]).unwrap();
            tamarin_theory::elaborate::elaborate(&parsed).unwrap()
        };
        let mut theory = parse(src);
        tamarin_accountability::translate(&mut theory).unwrap();
        let model = trace_model(&theory).unwrap();
        assert!(!model.contains("accounts for"));
        assert!(!model.contains("sorry"));
        assert!(model.contains("f/1 [private]"));
        let reread = parse(&model);
        assert_eq!(reread.lemmas().count(), 7);
        assert!(theory
            .lemmas()
            .map(|l| (&l.name, l.trace_quantifier))
            .eq(reread.lemmas().map(|l| (&l.name, l.trace_quantifier))));
        assert_eq!(reread.rules().count(), 1);
        assert_eq!(reread.restrictions().count(), 1);
        let module = embed(
            &theory,
            src,
            &[],
            &[],
            crate::certify::Restrictions::Ordinary,
        )
        .unwrap();
        assert!(module.contains("Accountability and the RP condition remain unproved"));
        assert!(module.contains(&format!("{:x}", Sha256::digest(src))));
    }
}
