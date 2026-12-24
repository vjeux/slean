//! spec 014 FR6, FR10: the range of loose bound variables and the support an expression node keeps are exact.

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

/// spec 014 FR6, FR10: for every node of a store holding every kind of term, closed and open,
/// with `let`s open and closed and variables on both sides of the kept range, the support
/// the node keeps is exactly the set of its loose bound variables, and is absent exactly
/// when it may not be kept (and for every `let`). Its range is one more than the last of them, or
/// that it isn't known, from 2^31 - 1 on.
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
    let small_ones = [0, 1, 2, 5, 29, 30, 31, 32, 40];
    let around_16_bits = 65_532..65_538;
    let last = (1 << 31) - 5..(1 << 31) + 2;
    let vars: Vec<ExprId> = (small_ones.into_iter().chain(around_16_bits))
        .chain([(1 << 20) - 2])
        .chain(last)
        .chain([u32::MAX - 1, u32::MAX])
        .map(|i| b.mk_bvar(i))
        .collect();
    terms.extend(&vars);
    let bi = BinderInfo::Default;
    // Every kind over open and closed children.
    for &p in &vars {
        for &q in &[vars[0], vars[3], vars[5], vars[6], vars[12], vars[17], c] {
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
        let range = vars.last().map_or(0, |&i| i.saturating_add(1));
        // (A binder's range is known if its body's is.)
        let known = n.loose_bvar_range() != u32::MAX;
        assert!(known || range >= (1 << 31) - 2, "{id:?}: {vars:?}");
        if known {
            assert_eq!(n.loose_bvar_range(), range, "{id:?}: {vars:?}");
            assert!(range < (1 << 31) - 1);
        }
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

/// spec 014 FR6: a term nested under more binders than 16 bits count is closed exactly when it reads
/// no variable past them.
#[test]
fn a_range_is_exact_under_any_number_of_binders() {
    let store = Store::new();
    let mut b = store.builder();
    let ty = b.mk_sort(LevelId::ZERO);
    let x = b.mk_name_from_dotted("x");
    let mut e = b.mk_bvar(200_000);
    for under in 0..200_010 {
        assert_eq!(
            b.expr(e).loose_bvar_range(),
            200_001u32.saturating_sub(under)
        );
        assert_eq!(b.expr(e).is_closed(), under > 200_000);
        e = match under % 3 {
            0 => b.mk_lam(x, ty, e, BinderInfo::Default),
            1 => b.mk_pi(x, ty, e, BinderInfo::Default),
            _ => b.mk_let(x, ty, ty, e, false),
        };
    }
    b.give_back();
}

/// spec 014 FR100: a node says whether its term has a free variable of the checker's own, for every kind of term, as a
/// walk over the term finds it. Somebody else's variable is none, and a row in a file doesn't say it.
#[test]
fn a_node_says_whether_its_term_has_an_own_variable() {
    fn has_own(st: &impl Terms, e: ExprId) -> bool {
        match st.expr_view(e) {
            ExprView::FVar(FVarId(i)) => i & FOREIGN_FVAR == 0,
            ExprView::App(x, y) | ExprView::Lam(_, x, y, _) | ExprView::Pi(_, x, y, _) => {
                has_own(st, x) || has_own(st, y)
            }
            ExprView::Let(_, x, y, z, _) => has_own(st, x) || has_own(st, y) || has_own(st, z),
            ExprView::MData(_, x) | ExprView::Proj(_, _, x) => has_own(st, x),
            _ => false,
        }
    }
    let store = Store::new();
    let mut b = store.builder();
    let x = b.mk_name_from_dotted("x");
    let none = b.intern_levels(&[]);
    let md = b.intern_mdata(KVMap(vec![]));
    let leaves = [
        b.mk_fvar(FVarId(3)),
        b.mk_fvar(FVarId(FOREIGN_FVAR | 3)),
        b.mk_const(x, none),
        b.mk_mvar(x),
        b.mk_bvar(0),
        b.mk_sort(LevelId::ZERO),
        b.mk_nat_small(3),
        b.mk_str_lit("s"),
    ];
    let mut terms = leaves.to_vec();
    let bi = BinderInfo::Default;
    for turn in [&leaves[..], &leaves[..2]] {
        for p in terms.clone() {
            for &q in turn {
                terms.extend([
                    b.mk_app(p, q),
                    b.mk_app(q, p),
                    b.mk_lam(x, p, q, bi),
                    b.mk_pi(x, q, p, bi),
                    b.mk_let(x, p, q, leaves[2], false),
                    b.mk_let(x, leaves[2], q, p, true),
                ]);
            }
            terms.extend([b.mk_mdata(md, p), b.mk_proj(x, 0, p)]);
        }
    }
    let mut own = 0;
    for &e in &terms {
        let n = *b.expr(e);
        assert_eq!(n.has_own_fvar(), has_own(&b, e), "{:?}", b.expr_view(e));
        assert!(!n.has_own_fvar() || n.has_fvar());
        let row = ExprNode::from_le_bytes(&n.to_le_bytes()).expect("a row");
        assert!(!row.has_own_fvar());
        own += usize::from(n.has_own_fvar());
    }
    assert!(
        own > 1000 && terms.len() - own > 500,
        "{own} of {}",
        terms.len()
    );
}
