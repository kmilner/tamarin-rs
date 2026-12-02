//! Variants of theories with user equations beside the built-in ones (pairing,
//! Diffie-Hellman, exclusive-or), and of kind-level products, on which the
//! contract export of Maude's listings gives up.
use super::*;
use tamarin_term::function_symbols::{Constructability, NoEqSym, Privacy};
use tamarin_term::lterm::{Name, NameTag};
use tamarin_term::subterm_rule::{CtxtStRule, StRhs};
use tamarin_term::term::{f_app_list, f_app_no_eq};

/// The query has a kind-level product (a Node beside the summands). Maude
/// lists its variants, which keep the input shared between the probe and the
/// observation. The contract export of Maude's listings gives up on a
/// kind-level product and no other in-process route lists variants, so a
/// proved-only session reduces the product but stops at the variants with
/// an error that points at the Maude backend.
#[test]
fn kind_level_ac_rewrite_variants_keep_shared_inputs_on_maude() {
    let symbol =
        |name, arity| NoEqSym::new(name, arity, Privacy::Public, Constructability::Constructor);
    let [a, b, c] = ["va", "vb", "vc"].map(|name| symbol(name.as_bytes(), 0));
    let f = symbol(b"variant_probe", 1);
    let mut sig = mset_maude_sig();
    sig.st_fun_syms.extend([a, b, c, f]);
    let [a, b, c] = [a, b, c].map(|head| f_app_no_eq(head, vec![]));
    let call = |arg| f_app_no_eq(f, vec![arg]);
    let rule = |lhs, term| {
        CtxtStRule::new(
            lhs,
            StRhs {
                term,
                positions: vec![],
            },
        )
    };
    let redex = sum(a.clone(), b.clone());
    sig.st_rules.insert(rule(redex.clone(), c.clone()));
    sig.st_rules.insert(rule(call(a.clone()), b.clone()));

    // Node is retained outside the redex. This product is legal at the Maude
    // kind level and cannot be captured in a Msg-sorted rewrite variable.
    let node = Term::Lit(Lit::Con(Name::new(NameTag::Node, "vnode")));
    let context = sum(sum(node.clone(), b.clone()), a.clone());
    let x = LVar::new("vx", LSort::Msg, 41);
    let var = Term::Lit(Lit::Var(x));
    let q = f_app_list(vec![context.clone(), call(var.clone()), var]);
    // The table has a rule at an AC root, which the certifier does not
    // accept: the session of a theory reduces along one path.
    let new =
        |sig| AlgebraSession::start_with_backend(MISSING, sig, AlgebraBackend::ProvedOnly).unwrap();
    let h = AlgebraSession::start_for_tamarin_theory(
        MISSING,
        sig.clone().refresh(),
        AlgebraBackend::ProvedOnly,
        Default::default(),
    )
    .unwrap();
    assert_eq!(h.reduce(&context).unwrap(), sum(node.clone(), c.clone()));
    if let Some(path) = tamarin_test_support::require_maude_path() {
        let oracle =
            AlgebraSession::start_with_backend(&path, sig.clone().refresh(), AlgebraBackend::Maude)
                .unwrap();
        let answers = oracle.variants(&q).unwrap();
        let mut found = [false; 2];
        for row in answers {
            let image = row
                .into_iter()
                .find(|(key, _)| *key == x)
                .map(|(_, value)| value)
                .unwrap_or(Term::Lit(Lit::Var(x)));
            if image == a {
                assert_eq!(oracle.reduce(&call(image)).unwrap(), b);
                found[0] = true;
            } else {
                assert!(matches!(image, Term::Lit(Lit::Var(w)) if w.sort == LSort::Msg));
                let value = call(image);
                assert_eq!(oracle.reduce(&value).unwrap(), value);
                found[1] = true;
            }
        }
        assert_eq!(found, [true; 2]);
    }
    let refused = h.variants(&q);
    assert!(unsupported_variants(&refused), "{refused:?}");
    assert_eq!((h.stats().var_count, h.stats().norm_count), (0, 0));

    sig.st_rules.insert(rule(redex, a));
    let ambiguous = new(sig.refresh());
    let refused = ambiguous.variants(&q);
    assert!(unsupported_variants(&refused), "{refused:?}");
    assert_eq!(ambiguous.stats().var_count, 0);
}

#[test]
fn user_equations_followed_by_pairing_compute_both_open_variants() {
    use tamarin_term::builtin::{fst, pair};

    let symbol =
        |name, arity| NoEqSym::new(name, arity, Privacy::Public, Constructability::Constructor);
    let stages = [b"g0", b"g1", b"g2", b"g3", b"g4", b"g5"].map(|s| symbol(s, 1));
    let [a, b] = [b"ga", b"gb"].map(|s| symbol(s, 0));
    let mut sig = pair_maude_sig();
    sig.st_fun_syms.extend(stages);
    sig.st_fun_syms.extend([a, b]);
    let [a, b] = [a, b].map(|f| f_app_no_eq(f, vec![]));
    let x = LVar::new("operand", LSort::Msg, 0);
    let var = Term::Lit(Lit::Var(x));
    let call = |head, arg| f_app_no_eq(head, vec![arg]);
    let rule = |lhs, term| {
        CtxtStRule::new(
            lhs,
            StRhs {
                term,
                positions: vec![],
            },
        )
    };
    for heads in stages.windows(2) {
        sig.st_rules.insert(rule(
            call(heads[0], var.clone()),
            call(heads[1], var.clone()),
        ));
    }
    sig.st_rules.insert(rule(
        call(stages[5], a.clone()),
        fst(pair(b.clone(), a.clone())),
    ));
    let q = f_app_list(vec![call(stages[0], var.clone()), var.clone()]);
    let sig = sig.refresh();
    let handle = AlgebraSession::start_for_tamarin_theory(
        MISSING,
        sig.clone(),
        AlgebraBackend::ProvedOnly,
        Default::default(),
    )
    .unwrap();
    let mut families = vec![handle.variants(&q).unwrap()];
    if let Some(path) = tamarin_test_support::require_maude_path() {
        let oracle = AlgebraSession::start_with_backend(&path, sig, AlgebraBackend::Maude).unwrap();
        families.push(oracle.variants(&q).unwrap());
    }
    for rows in families {
        let mut open = false;
        let mut specialized = false;
        for row in rows {
            let image = row
                .into_iter()
                .find(|(key, _)| *key == x)
                .map_or(var.clone(), |(_, t)| t);
            let value = handle.reduce(&call(stages[0], image.clone())).unwrap();
            if image == a {
                assert_eq!(value, b);
                specialized = true;
            } else {
                assert!(matches!(image, Term::Lit(Lit::Var(_))));
                assert_eq!(value, call(stages[5], image));
                open = true;
            }
        }
        assert!(open && specialized);
    }
    assert_eq!(
        (handle.stats().var_count, handle.stats().norm_count),
        (0, 0)
    );
    handle.check_backend_status().unwrap();
}

#[test]
fn mixed_dh_and_ground_result_equation_cover_open_and_specialized_inputs() {
    use tamarin_term::builtin::{exp, inv};
    use tamarin_term::lean_unification::test_support::reduction_for_convergent_theory;
    use tamarin_term::maude_sig::dh_maude_sig;

    let sym =
        |name, arity| NoEqSym::new(name, arity, Privacy::Public, Constructability::Constructor);
    let [tag, result] = [b"tag".as_slice(), b"result"].map(|name| sym(name, 0));
    let probe = sym(b"probe", 1);
    let mut sig = dh_maude_sig();
    sig.st_fun_syms.extend([tag, result, probe]);
    let [tag, result] = [tag, result].map(|f| f_app_no_eq(f, vec![]));
    let call = |x| f_app_no_eq(probe, vec![x]);
    sig.st_rules.insert(CtxtStRule::new(
        call(tag.clone()),
        StRhs {
            positions: vec![],
            term: exp(exp(result.clone(), tag.clone()), inv(tag.clone())),
        },
    ));
    let sig = sig.refresh();
    let x = LVar::new("input", LSort::Msg, 5);
    let var = Term::Lit(Lit::Var(x));
    let query = f_app_list(vec![call(var.clone()), var.clone()]);
    let proved_only = AlgebraSession::start_for_tamarin_theory(
        MISSING,
        sig.clone(),
        AlgebraBackend::ProvedOnly,
        Default::default(),
    )
    .unwrap();
    let mut families = vec![proved_only.variants(&query).unwrap()];
    if let Some(path) = tamarin_test_support::require_maude_path() {
        let oracle =
            AlgebraSession::start_with_backend(&path, sig.clone(), AlgebraBackend::Maude).unwrap();
        families.push(oracle.variants(&query).unwrap());
        assert_eq!(oracle.stats().var_count, 1);
    }
    for rows in families {
        let (mut open, mut specialized) = (false, false);
        for row in rows {
            let image = row
                .into_iter()
                .find(|(k, _)| *k == x)
                .map_or(var.clone(), |(_, v)| v);
            let t = call(image.clone());
            let value = reduction_for_convergent_theory(&sig, &t).unwrap().unwrap();
            if image == tag {
                assert_eq!(value, result);
                specialized = true;
            } else {
                assert!(matches!(image, Term::Lit(Lit::Var(v)) if v.sort == LSort::Msg));
                assert_eq!(value, t);
                open = true;
            }
        }
        assert!(open && specialized);
    }
}

#[test]
fn certified_ground_rule_beyond_frontier_returns_open_and_specialized_variants() {
    let public =
        |name, arity| NoEqSym::new(name, arity, Privacy::Public, Constructability::Constructor);
    let probe = public(b"probe".as_slice(), 1);
    let marker = public(b"marker", 0);
    let ok = public(b"ok", 0);
    let mut sig = mset_maude_sig();
    sig.st_fun_syms.extend([probe, marker, ok]);
    let marker = f_app_no_eq(marker, vec![]);
    let ok = f_app_no_eq(ok, vec![]);
    let call = |x| f_app_no_eq(probe, vec![x]);
    sig.st_rules.insert(CtxtStRule::new(
        call(marker.clone()),
        StRhs {
            positions: vec![],
            term: ok.clone(),
        },
    ));
    let sig = sig.refresh();
    let x = LVar::new("input", LSort::Msg, 5);
    let var = Term::Lit(Lit::Var(x));
    let node = Term::Lit(Lit::Con(Name::new(NameTag::Node, "node")));
    // The six-factor AC observation exceeds the bounded frontier's work allowance.
    // Its Node factor also exercises ordinary terms at the common kind.
    let product = (0..5).fold(node, |acc, _| sum(acc, marker.clone()));
    let query = f_app_list(vec![call(var.clone()), var.clone(), product]);
    let proved_only =
        AlgebraSession::start_with_backend(MISSING, sig.clone(), AlgebraBackend::ProvedOnly)
            .unwrap();
    let check = |backend: &AlgebraSession| {
        let rows = backend.variants(&query).unwrap();
        let (mut open, mut specialized) = (false, false);
        for row in rows {
            let image = row
                .into_iter()
                .find(|(key, _)| *key == x)
                .map_or(var.clone(), |(_, t)| t);
            if image == marker {
                assert_eq!(backend.reduce(&call(image)).unwrap(), ok);
                specialized = true;
            } else {
                assert!(matches!(image, Term::Lit(Lit::Var(v)) if v.sort == LSort::Msg));
                let t = call(image);
                assert_eq!(backend.reduce(&t).unwrap(), t);
                open = true;
            }
        }
        assert!(open && specialized);
    };
    if let Some(path) = tamarin_test_support::require_maude_path() {
        let maude = AlgebraSession::start_with_backend(&path, sig, AlgebraBackend::Maude).unwrap();
        check(&maude);
        assert_eq!(maude.stats().var_count, 1);
    }
    check(&proved_only);
    assert_eq!(proved_only.stats().var_count, 0);
}

/// The query has a kind-level product (a Node beside the XOR summands). Maude
/// lists the variants of the decryption and keeps the residual. A
/// proved-only session reduces the product to the same residual, but the
/// contract export of Maude's listings gives up on a kind-level product and
/// no other in-process route lists variants, so it stops at the variants with
/// an error that points at the Maude backend.
#[test]
fn kind_level_xor_decryption_variants_preserve_the_residual_on_maude() {
    use tamarin_term::builtin::{sdec, senc, xor, zero_const};
    use tamarin_term::maude_sig::{minimal_maude_sig, sym_enc_maude_sig, xor_maude_sig};

    let sig = minimal_maude_sig(false)
        .merge(sym_enc_maude_sig())
        .merge(xor_maude_sig());
    let message = pub_term("message");
    let key = pub_term("key");
    let x = LVar::new("key", LSort::Msg, 0);
    let variable = Term::Lit(Lit::Var(x));
    let node = Term::Lit(Lit::Con(Name::new(NameTag::Node, "event")));
    let decrypt = |k| sdec(senc(message.clone(), key.clone()), k);
    // Cancellation groups the two messages. The remaining unit cannot
    // disappear against a Node since XOR's rule variables have sort Msg.
    let product = xor(xor(node.clone(), message.clone()), message.clone());
    let residual = xor(node.clone(), zero_const());
    let query = f_app_list(vec![
        decrypt(variable.clone()),
        variable.clone(),
        product.clone(),
    ]);
    let check = |h: &AlgebraSession| {
        assert_eq!(h.reduce(&product).unwrap(), residual);
        let rows = h.variants(&query).unwrap();
        let (mut open, mut specialized) = (false, false);
        for row in rows {
            let image = row
                .into_iter()
                .find(|(v, _)| *v == x)
                .map_or(variable.clone(), |(_, t)| t);
            let t = decrypt(image.clone());
            if image == key {
                assert_eq!(h.reduce(&t).unwrap(), message);
                specialized = true;
            } else {
                assert!(matches!(image, Term::Lit(Lit::Var(v)) if v.sort == LSort::Msg));
                assert_eq!(h.reduce(&t).unwrap(), t);
                open = true;
            }
        }
        assert!(open && specialized);
    };
    let proved_only =
        AlgebraSession::start_with_backend(MISSING, sig.clone(), AlgebraBackend::ProvedOnly)
            .unwrap();
    assert_eq!(proved_only.reduce(&product).unwrap(), residual);
    let refused = proved_only.variants(&query);
    assert!(unsupported_variants(&refused), "{refused:?}");
    assert_eq!(proved_only.stats().var_count, 0);
    assert_eq!(proved_only.stats().norm_count, 0);
    if let Some(path) = tamarin_test_support::require_maude_path() {
        check(&AlgebraSession::start_with_backend(&path, sig, AlgebraBackend::Maude).unwrap());
    }
}
