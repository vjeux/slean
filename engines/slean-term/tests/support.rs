//! spec 014 FR10: the support an expression node keeps is exact.

use slean_term::*;
use std::collections::BTreeSet;

/// The loose bound variables of `e`, found by a walk over its views alone (nothing a node
/// keeps), and whether the node may keep them: a closed term always may; an open one
/// may not when it has a variable at `SUPPORT_MAX_RANGE` or above, or an open child that is a `let` or
/// may not keep its own.
fn walk(st: &impl Terms, e: ExprId) -> (BTreeSet<u32>, bool) {
    let shift = |s: BTreeSet<u32>| -> BTreeSet<u32> {
        s.into_iter().filter(|&i| i > 0).map(|i| i - 1).collect()
    };
    let view = st.expr_view(e);
    let kids: Vec<(ExprId, bool)> = match view {
        ExprView::App(f, a) => vec![(f, false), (a, false)],
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => vec![(t, false), (b, true)],
        ExprView::Let(_, t, v, b, _) => vec![(t, false), (v, false), (b, true)],
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => vec![(x, false)],
        _ => vec![],
    };
    let mut vars = BTreeSet::new();
    let mut keeps = true;
    if let ExprView::BVar(i) = view {
        vars.insert(i);
    }
    for (k, under) in kids {
        let (kv, kk) = walk(st, k);
        let open = !kv.is_empty();
        if open && (!kk || matches!(st.expr_view(k), ExprView::Let(..))) {
            keeps = false;
        }
        vars.extend(if under { shift(kv) } else { kv });
    }
    if vars.last().is_some_and(|&i| i >= SUPPORT_MAX_RANGE) {
        keeps = false;
    }
    if vars.is_empty() {
        keeps = true;
    }
    (vars, keeps)
}

/// spec 014 FR10: for every node of a store holding every kind of term, closed and open,
/// with `let`s open and closed and variables on both sides of the kept range, the support
/// the node keeps is exactly the set of its loose bound variables, and is absent exactly
/// when it may not be kept (and for every `let`).
#[test]
fn support_masks_are_exact_for_every_kind() {
    let store = Store::new();
    let mut b = store.builder();
    let nat = b.mk_name_from_dotted("Nat");
    let x = b.mk_name_from_dotted("x");
    let u = b.mk_name_from_dotted("u");
    let lu = b.mk_param(u);
    let ls = b.intern_levels(&[lu]);
    let c = b.mk_const(nat, ls);
    let sort = b.mk_sort(lu);
    let fv = b.mk_fvar(FVarId(3));
    let mv = b.mk_mvar(x);
    let small = b.mk_nat_small(7);
    let big = b.mk_nat_lit(&Natural::from_limbs(vec![1, 2, 3]));
    let s = b.mk_str_lit("s");
    let md = b.intern_mdata(KVMap(vec![]));
    let mut terms = vec![c, sort, fv, mv, small, big, s];
    let vars: Vec<ExprId> = [0, 1, 2, 5, 29, 30, 31, 32, 40]
        .iter()
        .map(|&i| b.mk_bvar(i))
        .collect();
    terms.extend(&vars);
    let bi = BinderInfo::Default;
    // Every kind over open and closed children.
    for &p in &vars {
        for &q in &[vars[0], vars[3], vars[5], vars[6], c] {
            let app = b.mk_app(p, q);
            let lam = b.mk_lam(x, q, app, bi);
            let pi = b.mk_pi(x, p, app, bi);
            let open_let = b.mk_let(x, q, p, app, false);
            let closed_let = b.mk_let(x, c, c, vars[0], true);
            let over_open_let = b.mk_app(open_let, q);
            let over_closed_let = b.mk_app(closed_let, p);
            let lam_over_let = b.mk_lam(x, c, open_let, bi);
            let proj = b.mk_proj(nat, 0, app);
            let mdata = b.mk_mdata(md, lam);
            terms.extend([
                app,
                lam,
                pi,
                open_let,
                closed_let,
                over_open_let,
                over_closed_let,
                lam_over_let,
                proj,
                mdata,
            ]);
        }
    }
    // Binders that bring a range above the kept one back into it, and closed terms over
    // terms that do not keep their support.
    let mut deep = vars[7];
    for _ in 0..40 {
        deep = b.mk_lam(x, c, deep, bi);
        let app = b.mk_app(deep, vars[1]);
        terms.extend([deep, app]);
    }
    drop(b);
    let frozen = store.freeze();
    let mut seen = 0;
    let mut kept = 0;
    let mut absent = 0;
    frozen.for_each_expr(|id, n| {
        if n.kind() == ExprKind::Hole {
            return;
        }
        seen += 1;
        let (vars, keeps) = walk(&frozen, id);
        let expected = if n.kind() == ExprKind::Let || !keeps {
            None
        } else {
            Some(vars.iter().fold(0u32, |m, &i| m | 1 << i))
        };
        assert_eq!(
            n.support_mask(),
            expected,
            "support of {id:?} ({:?}, loose variables {vars:?})",
            n.kind()
        );
        match expected {
            Some(m) if m != 0 => kept += 1,
            None => absent += 1,
            _ => {}
        }
    });
    // The store exercises both outcomes, on many terms.
    assert!(
        seen > 300 && kept > 50 && absent > 50,
        "{seen} {kept} {absent}"
    );
    assert!(terms.len() > 300);
}
