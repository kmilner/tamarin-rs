use super::*;

fn union(factors: Vec<LNTerm>) -> LNTerm {
    f_app_ac(AcSym::Union, factors)
}

#[test]
fn one_symmetric_coordinate_does_not_determine_a_variant_output() {
    // The assignments (W,Z)=(a,b) and (b,a) have the same image W+Z.
    for width in [3, 4] {
        let w = msg_var("w", 10);
        let z = msg_var("z", 11);
        let h = handle(vec![(
            select(pattern(width), union(vec![w.clone(), z])),
            wrap(w),
        )]);
        assert!(unsupported_variants(
            &h.variants(&select(msg_var("x", 20), msg_var("y", 21)))
        ));
    }
}
