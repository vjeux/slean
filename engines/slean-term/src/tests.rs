use crate::*;
use std::sync::Arc;

#[test]
fn names_hash_like_lean() {
    let store = Store::new();
    let mut b = store.builder();
    let nat = b.mk_name_from_dotted("Nat");
    let add = b.mk_name_from_dotted("Nat.add");
    assert_eq!(b.name_view(add), NameView::Str(nat, b.intern_str("add")));
    let expect = hash::lean_mix_hash(
        hash::lean_mix_hash(1723, hash::lean_string_hash("Nat")),
        hash::lean_string_hash("add"),
    );
    assert_eq!(b.name_hash(add), expect);
    assert_eq!(b.name_to_string(add), "Nat.add");
    let n = b.mk_name_from_dotted("_private.0.x");
    assert_eq!(b.name_to_string(n), "_private.0.x");
    let empty = b.mk_name_str(add, "");
    let below = b.mk_name_str(empty, "x y");
    assert_eq!(b.name_to_string(below), "Nat.add.«».x y");
    assert_eq!(b.name_to_string(NameId::ANONYMOUS), "[anonymous]");
    assert!(matches!(
        b.name_view(b.name_view(n).prefix()),
        NameView::Num(_, NameNumber::Small(0))
    ));
}

/// spec 014 FR78: a name's number is any natural number. Numbers from 2^64 on are other names than
/// the same numbers cut to 64 bits and than the strings of their digits; Lean hashes them all as 17.
#[test]
fn a_name_s_number_has_any_size() {
    let store = Store::new();
    let mut b = store.builder();
    let x = b.mk_name_from_dotted("x");
    let two_64 = "18446744073709551616";
    let texts = [
        "0",
        "17",
        "18446744073709551615",
        two_64,
        "18446744073709551617",
        "99999999999999999999",
        "100000000000000000000",
        "340282366920938463463374607431768211456",
    ];
    let ids = texts.map(|t| b.mk_name_num_of_digits(x, t));
    for (i, &id) in ids.iter().enumerate() {
        assert_eq!(b.name_to_string(id), format!("x.{}", texts[i]));
        assert_eq!(b.mk_name_num_of_digits(x, &format!("00{}", texts[i])), id);
        assert_eq!(b.mk_name_from_dotted(&format!("x.{}", texts[i])), id);
        let NameView::Num(p, n) = b.name_view(id) else {
            panic!("a number");
        };
        assert_eq!((p, n.small().is_some()), (x, i < 3));
        let limbs = b.name_number_limbs(n);
        assert_eq!(b.mk_name_num_of_limbs(x, &limbs), id);
        assert_eq!(
            b.mk_name_num_of_limbs(x, &[&limbs[..], &[0, 0]].concat()),
            id
        );
        for (j, &other) in ids.iter().enumerate() {
            assert_eq!(id == other, i == j);
            let NameView::Num(_, m) = b.name_view(other) else {
                panic!("a number");
            };
            assert_eq!(b.name_number_cmp(n, m), i.cmp(&j));
        }
    }
    assert_eq!(b.mk_name_num(x, u64::MAX), ids[2]);
    assert_eq!(b.mk_name_num_of_limbs(x, &[0, 1]), ids[3]);
    assert_eq!(b.mk_name_num_of_limbs(x, &[1, 1]), ids[4]);
    assert_eq!(b.mk_name_num_of_limbs(x, &[0, 0, 1]), ids[7]);
    assert_ne!(b.mk_name_str(x, two_64), ids[3]);
    assert_eq!(b.name_hash(ids[3]), hash::lean_mix_hash(b.name_hash(x), 17));
    assert_eq!(b.name_hash(ids[3]), b.name_hash(ids[4]));
    // What a file has for such a number is one of these texts and no other of the same number.
    for (i, t) in texts.iter().enumerate() {
        assert_eq!(crate::is_big_name_number(t), i >= 3, "{t}");
        assert!(!crate::is_big_name_number(&format!("0{t}")), "0{t}");
    }
    for t in [
        "",
        "+18446744073709551616",
        "1844674407370955161x",
        "１８４４６７４４０７３７０９５５１６１６",
    ] {
        assert!(!crate::is_big_name_number(t), "{t:?}");
    }
}

/// spec 014 FR78: an overlay that drops its terms keeps its names, those with a number from 2^64 on
/// too, whatever big numbers it holds afterwards.
#[test]
fn an_overlay_s_long_numbers_outlive_its_terms() {
    let store = Store::new();
    let held = store
        .builder()
        .mk_name_from_dotted("x.18446744073709551616");
    let frozen = store.freeze();
    let mut l = frozen.local();
    assert_eq!(l.mk_name_from_dotted("x.18446744073709551616"), held);
    l.mk_nat_lit(&Natural::from_limbs(vec![1, 1]));
    let n = l.mk_name_from_dotted("x.18446744073709551618");
    assert!(n.is_local());
    l.clear_terms();
    l.mk_nat_lit(&Natural::from_limbs(vec![7, 7]));
    assert_eq!(l.name_to_string(n), "x.18446744073709551618");
    assert_eq!(l.mk_name_from_dotted("x.18446744073709551618"), n);
    assert_ne!(l.mk_name_from_dotted("x.18446744073709551619"), n);
}

trait Prefix {
    fn prefix(self) -> NameId;
}
impl Prefix for NameView {
    fn prefix(self) -> NameId {
        match self {
            NameView::Str(p, _) | NameView::Num(p, _) => p,
            NameView::Anonymous => NameId::ANONYMOUS,
        }
    }
}

#[test]
fn hash_consing_and_metadata() {
    let store = Store::new();
    let mut b = store.builder();
    let u = b.mk_name_from_dotted("u");
    let pu = b.mk_param(u);
    let s = b.mk_sort(pu);
    assert!(b.expr(s).has_level_param());
    let x = b.mk_name_from_dotted("x");
    let v0 = b.mk_bvar(0);
    let v1 = b.mk_bvar(1);
    let app = b.mk_app(v1, v0);
    assert_eq!(b.expr(app).loose_bvar_range(), 2);
    let lam = b.mk_lam(x, s, app, BinderInfo::Implicit);
    assert_eq!(b.expr(lam).loose_bvar_range(), 1);
    assert!(b.expr(lam).has_level_param());
    assert_eq!(b.binder_info(lam), BinderInfo::Implicit);
    // Binder info and names are part of identity.
    let lam2 = b.mk_lam(x, s, app, BinderInfo::Default);
    assert_ne!(lam, lam2);
    let y = b.mk_name_from_dotted("y");
    assert_ne!(lam, b.mk_lam(y, s, app, BinderInfo::Implicit));
    assert_eq!(lam, b.mk_lam(x, s, app, BinderInfo::Implicit));
    let f = b.mk_fvar(FVarId(7));
    assert!(b.expr(f).has_fvar());
    let big = b.mk_nat_lit(&Natural::from_limbs(vec![1, 2]));
    let big2 = b.mk_nat_lit(&Natural::from_limbs(vec![1, 2]));
    assert_eq!(big, big2);
    assert!(matches!(
        b.expr_view(big),
        ExprView::Nat(crate::NatValue::Big(_))
    ));
    let small = b.mk_nat_lit(&Natural::from_limbs(vec![5, 0, 0]));
    assert_eq!(b.expr_view(small), ExprView::Nat(crate::NatValue::Small(5)));
    let lit = b.mk_str_lit("héllo");
    match b.expr_view(lit) {
        ExprView::Str(s) => assert_eq!(b.str(s), "héllo"),
        other => panic!("{other:?}"),
    }
}

/// spec 014 DEC-20: a binder's name and info, a `let`'s name, body and flag, and a projection's
/// structure are kept beside the nodes, and read back alike from a store, the same store frozen
/// (a table by rank), thawed, and an overlay on it.
#[test]
fn cold_fields_are_kept_beside_the_nodes() {
    let store = Store::new();
    let mut b = store.builder();
    let (x, y, s) = (
        b.mk_name_from_dotted("x"),
        b.mk_name_from_dotted("y"),
        b.mk_name_from_dotted("Prod"),
    );
    let ty = b.mk_sort(LevelId::ZERO);
    let v0 = b.mk_bvar(0);
    let lam = b.mk_lam(x, ty, v0, BinderInfo::Implicit);
    let pi = b.mk_pi(y, ty, v0, BinderInfo::InstImplicit);
    let let_ = b.mk_let(y, ty, lam, v0, true);
    let proj = b.mk_proj(s, 1, lam);
    let terms = [lam, pi, let_, proj];
    let views: Vec<ExprView> = terms.iter().map(|&e| b.expr_view(e)).collect();
    assert_eq!(views[0], ExprView::Lam(x, ty, v0, BinderInfo::Implicit));
    assert_eq!(views[2], ExprView::Let(y, ty, lam, v0, true));
    assert_eq!(b.binder_name(pi), y);
    assert_eq!(b.binder_info(pi), BinderInfo::InstImplicit);
    assert_eq!((b.let_body(let_), b.let_nondep(let_)), (v0, true));
    assert_eq!(b.proj_struct(proj), s);
    b.give_back();
    let frozen = store.freeze();
    for (&e, v) in terms.iter().zip(&views) {
        assert_eq!(&frozen.expr_view(e), v, "frozen");
    }
    {
        let mut l = frozen.local();
        let z = l.mk_name_str(NameId::ANONYMOUS, "z");
        let local = l.mk_lam(z, ty, lam, BinderInfo::StrictImplicit);
        assert_eq!(
            l.expr_view(local),
            ExprView::Lam(z, ty, lam, BinderInfo::StrictImplicit)
        );
        // A term of the store is found there, its cold fields included.
        assert_eq!(l.mk_lam(x, ty, v0, BinderInfo::Implicit), lam);
        assert_ne!(l.mk_lam(x, ty, v0, BinderInfo::Default), lam);
    }
    let thawed = frozen
        .thaw()
        .unwrap_or_else(|_| panic!("a store built in memory thaws"));
    for (&e, v) in terms.iter().zip(&views) {
        assert_eq!(&thawed.expr_view(e), v, "thawed");
    }
}

/// spec 014 FR55: a store frozen and thawed again and again (one declaration at a time, as
/// `lean` checks a file) keeps the cold fields of what it interned in each round, beside the
/// nodes, and those of a bulk load in its table.
#[test]
fn cold_fields_survive_freezes_and_thaws() {
    let store = Store::new();
    let mut store = {
        let bulk = store.bulk_exprs(4, false);
        let w = bulk.writer();
        let raw = |kind, a, b, c, d| RawExpr {
            kind,
            bits: 0,
            a,
            b,
            c,
            d,
        };
        assert!(w.claim_write(0, raw(ExprKind::Sort, 0, 0, 0, 0)));
        assert!(w.claim_write(1, raw(ExprKind::BVar, 0, 0, 0, 0)));
        assert!(w.claim_write(2, raw(ExprKind::Let, 0, 0, 1, 1)));
        assert!(w.claim_write(3, raw(ExprKind::Lam, 0, 0, 1, 0)));
        let held = w.finish().expect("one range").expect("ids claimed");
        assert!(bulk.publish(held.written()));
        drop(bulk);
        store.bulk_finish_exprs(4).expect("built");
        store
    };
    let mut made: Vec<(ExprId, ExprView)> = Vec::new();
    for round in 0..4u32 {
        let mut b = store.builder();
        let x = b.mk_name_str(NameId::ANONYMOUS, &format!("x{round}"));
        let ty = b.mk_sort(LevelId::ZERO);
        let v0 = b.mk_bvar(0);
        let lam = b.mk_lam(x, ty, v0, BinderInfo::Implicit);
        let inner = b.mk_pi(x, ty, lam, BinderInfo::InstImplicit);
        for e in [lam, inner] {
            made.push((e, b.expr_view(e)));
        }
        b.give_back();
        let frozen = store.freeze();
        // The bulk load's `let` keeps its body, its binder no name.
        assert_eq!(frozen.let_body(ExprId(2)), ExprId(1));
        assert_eq!(frozen.binder_name(ExprId(3)), NameId::ANONYMOUS);
        for (e, v) in &made {
            assert_eq!(&frozen.expr_view(*e), v, "round {round}, frozen");
        }
        store = frozen
            .thaw()
            .unwrap_or_else(|_| panic!("a store built in memory thaws"));
        for (e, v) in &made {
            assert_eq!(&store.expr_view(*e), v, "round {round}, thawed");
        }
    }
}

#[test]
fn concurrent_interning_agrees() {
    let store = Arc::new(Store::new());
    let threads: Vec<_> = (0..8)
        .map(|t| {
            let store = store.clone();
            slean_base::thread::spawn(move || {
                let mut b = store.builder();
                let mut out = Vec::new();
                for i in 0..2000u32 {
                    let k = (i * 7 + t) % 500;
                    let n = b.mk_name_from_dotted(&format!("n{k}"));
                    let c = b.mk_const(n, LevelsId::EMPTY);
                    let v = b.mk_bvar(k % 13);
                    out.push((k, b.mk_app(c, v)));
                }
                out
            })
        })
        .collect();
    let mut seen = std::collections::HashMap::new();
    for t in threads {
        for (k, id) in t.join().expect("thread") {
            assert_eq!(*seen.entry(k).or_insert(id), id);
        }
    }
    assert_eq!(seen.len(), 500);
}

#[test]
fn local_overlay_reuses_base_ids() {
    let store = Store::new();
    let (lam, c) = {
        let mut b = store.builder();
        let n = b.mk_name_from_dotted("Nat");
        let c = b.mk_const(n, LevelsId::EMPTY);
        let x = b.mk_name_from_dotted("x");
        let v = b.mk_bvar(0);
        (b.mk_lam(x, c, v, BinderInfo::Default), c)
    };
    let frozen = store.freeze();
    let mut l = frozen.local();
    let x = l.mk_name_from_dotted("x");
    let v = l.mk_bvar(0);
    assert!(!x.is_local());
    assert_eq!(l.mk_lam(x, c, v, BinderInfo::Default), lam);
    let f = l.mk_fvar(FVarId(1));
    assert!(f.is_local());
    let app = l.mk_app(lam, f);
    assert!(app.is_local());
    assert_eq!(l.mk_app(lam, f), app);
    assert_eq!(l.expr_view(app), ExprView::App(lam, f));
    let fresh = l.mk_name_from_dotted("Fresh.name");
    assert!(fresh.is_local());
    assert_eq!(l.name_to_string(fresh), "Fresh.name");
    l.clear();
    assert_eq!(l.num_local_exprs(), 0);
    let f2 = l.mk_fvar(FVarId(2));
    assert!(f2.is_local());
}

#[test]
fn metadata_roundtrip() {
    let store = Store::new();
    let mut b = store.builder();
    let k = b.mk_name_from_dotted("noImplicitLambda");
    let s = b.intern_str("abc");
    let syn = b.intern_syntax(SyntaxNode::Atom {
        info: SourceInfo::Original {
            leading: Substring {
                str: s,
                start: 0,
                stop: 1,
            },
            pos: 1,
            trailing: Substring {
                str: s,
                start: 2,
                stop: 3,
            },
            end_pos: 2,
        },
        val: s,
    });
    let m = b.intern_mdata(KVMap(vec![
        (k, DataValue::Bool(true)),
        (k, DataValue::Syntax(syn)),
    ]));
    let m2 = b.intern_mdata(KVMap(vec![
        (k, DataValue::Bool(true)),
        (k, DataValue::Syntax(syn)),
    ]));
    assert_eq!(m, m2);
    let z = b.mk_nat_small(0);
    let e = b.mk_mdata(m, z);
    assert_eq!(b.expr_view(e), ExprView::MData(m, z));
}

#[test]
fn frozen_iteration_skips_unused_slots() {
    let store = Store::new();
    let ids: Vec<ExprId> = {
        let mut b = store.builder();
        (0..10).map(|i| b.mk_bvar(i)).collect()
    };
    // A second builder reserves another block; its unused tail must not be visited.
    {
        let mut b2 = store.builder();
        b2.mk_bvar(100);
    }
    let frozen = store.freeze();
    let mut seen = Vec::new();
    frozen.for_each_expr(|id, n| seen.push((id, n.kind())));
    assert_eq!(seen.len(), 11);
    assert!(ids.iter().all(|id| seen.iter().any(|(s, _)| s == id)));
    let mut names = 0;
    frozen.for_each_name(|_, _| names += 1);
    assert_eq!(names, 1);
}

#[test]
fn alpha_equivalent_terms_hash_alike() {
    let store = Store::new();
    let mut b = store.builder();
    let n = b.mk_name_from_dotted("Nat");
    let c = b.mk_const(n, LevelsId::EMPTY);
    let v = b.mk_bvar(0);
    let x = b.mk_name_from_dotted("x");
    let y = b.mk_name_from_dotted("y");
    let e1 = b.mk_lam(x, c, v, BinderInfo::Default);
    let e2 = b.mk_lam(y, c, v, BinderInfo::Implicit);
    assert_ne!(e1, e2);
    assert_eq!(b.expr(e1).hash(), b.expr(e2).hash());
    let p = b.mk_pi(x, c, v, BinderInfo::Default);
    assert_ne!(b.expr(e1).hash(), b.expr(p).hash());
}

/// spec 014 FR76: `let`s that differ only in their bodies hash apart, the body being the one
/// child a node keeps cold: a store holding many such `let`s probes no long chain to intern one.
#[test]
fn lets_differing_only_in_their_bodies_hash_apart() {
    let store = Store::new();
    let mut b = store.builder();
    let n = b.mk_name_from_dotted("Nat");
    let c = b.mk_const(n, LevelsId::EMPTY);
    let x = b.mk_name_from_dotted("x");
    let v = b.mk_bvar(3);
    let (body1, body2) = (b.mk_bvar(0), b.mk_bvar(1));
    let l1 = b.mk_let(x, c, v, body1, false);
    let l2 = b.mk_let(x, c, v, body2, false);
    assert_ne!(l1, l2);
    let (h1, h2) = (
        b.expr(l1).hash_cold(|| b.cold(l1)),
        b.expr(l2).hash_cold(|| b.cold(l2)),
    );
    assert_ne!(h1, h2);
    // A binder's name and binder info stay out of its hash (alpha-equivalent terms).
    let lam = b.mk_lam(x, c, v, BinderInfo::Default);
    assert_eq!(b.expr(lam).hash_cold(|| b.cold(lam)), b.expr(lam).hash());
}

/// spec 017 FR52: a node's derived fields come from its structural fields alone
/// ([`NameNode::build`], [`LevelNode::build`], [`ExprNode::build`] over a [`NodeEnv`], with the
/// side tables' hashes from [`hash::lean_string_hash`], [`levels_hash_flags_with`] and
/// [`big_nat_hash`]): rebuilt children first from a store's rows, as a pack's unpack does with no
/// store, every row is the one the store interned.
#[test]
fn every_node_rebuilds_from_its_structural_fields() {
    let store = Store::new();
    let mut b = store.builder();
    let (u, x, c) = (
        b.mk_name_from_dotted("u"),
        b.mk_name_from_dotted("x.y"),
        b.mk_name_from_dotted("Nat.succ"),
    );
    let n7 = b.mk_name_num(x, 7);
    let pu = b.mk_param(u);
    let su = b.mk_succ(pu);
    let m = b.mk_max(pu, su);
    let s = b.mk_sort(m);
    let ls = b.intern_levels(&[pu, su]);
    let k = b.mk_const(c, ls);
    let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
    let app = b.mk_app(k, v0);
    let lam = b.mk_lam(n7, s, app, BinderInfo::Implicit);
    let body = b.mk_app(lam, v1);
    let big = b.mk_nat_lit(&Natural::from_limbs(vec![1, 2]));
    let lit = b.mk_str_lit("héllo");
    let inner = b.mk_app(body, lit);
    let l2 = b.mk_let(x, s, big, inner, false);
    let _ = b.mk_proj(c, 1, l2);
    b.give_back();
    let f = store.freeze();
    let counts = f.counts();
    struct Rebuilt<'a, T: Terms> {
        t: &'a T,
        names: Vec<NameNode>,
        levels: Vec<(u64, u8)>,
        exprs: Vec<ExprNode>,
    }
    impl<T: Terms> NodeEnv for Rebuilt<'_, T> {
        fn e(&self, e: ExprId) -> ExprNode {
            self.exprs[e.0 as usize]
        }
        fn level_info(&self, l: LevelId) -> (u64, u8) {
            self.levels[l.0 as usize]
        }
        fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
            levels_hash_flags_with(self.t.levels(ls).iter().map(|l| self.levels[l.0 as usize]))
        }
    }
    let mut r = Rebuilt {
        t: &f,
        names: Vec::new(),
        levels: Vec::new(),
        exprs: Vec::new(),
    };
    for i in 0..counts.names {
        let stored = *f.name(NameId(i));
        let n = NameNode::build(
            stored.view(),
            |p| r.names[p.0 as usize].hash(),
            |s| hash::lean_string_hash(f.str(s)),
        );
        assert_eq!(n, stored, "name {i}");
        r.names.push(n);
    }
    for i in 0..counts.levels {
        let stored = *f.level(LevelId(i));
        let l = LevelNode::build(
            stored.view(),
            |c| r.levels[c.0 as usize],
            |n| r.names[n.0 as usize].hash(),
        );
        assert_eq!(l, stored, "level {i}");
        let flags = (if l.has_param() { LEVEL_HAS_PARAM } else { 0 })
            | (if l.has_mvar() { LEVEL_HAS_MVAR } else { 0 });
        r.levels.push((l.hash(), flags));
    }
    for i in 0..counts.exprs {
        let stored = *f.expr(ExprId(i));
        let (e, cold) = ExprNode::build(f.expr_view(ExprId(i)), &r);
        assert_eq!(e, stored, "expr {i}");
        if e.has_cold() {
            assert_eq!(cold, f.cold(ExprId(i)), "expr {i}'s cold fields");
        }
        r.exprs.push(e);
    }
    assert!(counts.exprs >= 10 && counts.names >= 6);
}

/// spec 014 FR46: an overlay keeps the substitutions done on its terms, each kind apart, carried
/// with its parts, until its terms go.
#[test]
fn an_overlay_keeps_its_substitutions_until_its_terms_go() {
    let base = Store::new().freeze();
    let mut l = base.local();
    let u = l.mk_name_str(NameId::ANONYMOUS, "u");
    let pu = l.mk_param(u);
    let s = l.mk_sort(pu);
    let one = l.mk_succ(LevelId::ZERO);
    let r = l.mk_sort(one);
    fn memo<'m>(l: &'m mut Local<'_>) -> &'m mut SubstMemo {
        l.subst_memo().expect("an overlay keeps them")
    }
    let (ps, ls) = ([u.raw()], [one.raw()]);
    let k = Subst::LParams(false);
    assert_eq!(memo(&mut l).get(s, k, &ps, &ls), None);
    memo(&mut l).insert(s, k, &ps, &ls, (r, 0));
    assert_eq!(memo(&mut l).get(s, k, &ps, &ls), Some((r, 0)));
    // Another kind, other levels, other parameters: none kept.
    assert_eq!(memo(&mut l).get(s, Subst::LParams(true), &ps, &ls), None);
    assert_eq!(memo(&mut l).get(s, k, &ps, &[LevelId::ZERO.raw()]), None);
    assert_eq!(memo(&mut l).get(s, k, &[], &ls), None);
    // A term's bound variables by terms, apart from the levels.
    let b0 = l.mk_bvar(0);
    memo(&mut l).insert(b0, Subst::Rev, &[r.raw()], &[], (r, 1));
    assert_eq!(
        memo(&mut l).get(b0, Subst::Rev, &[r.raw()], &[]),
        Some((r, 1))
    );
    assert_eq!(memo(&mut l).get(b0, Subst::Rev, &[s.raw()], &[]), None);
    // Kept with the overlay's parts for its next session.
    let mut parts = crate::LocalParts::default();
    l.leave(&mut parts);
    let mut l = Local::from_parts(&base, &mut parts);
    assert_eq!(memo(&mut l).get(s, k, &ps, &ls), Some((r, 0)));
    // Its terms cleared, the results (which may be its terms) go with them.
    l.clear_terms();
    assert_eq!(memo(&mut l).get(s, k, &ps, &ls), None);
    assert_eq!(memo(&mut l).get(b0, Subst::Rev, &[r.raw()], &[]), None);
}

/// spec 014 FR8: what an overlay left behind is freed without a store made for it. (Red first: each took a new store, some
/// 25 MB of mappings, which a thread made and gave back whenever it went on with another session.)
#[test]
#[cfg(target_os = "linux")]
fn an_overlay_s_parts_are_freed_without_a_store() {
    // (this thread's: the page faults that needed no disk)
    let faults = || -> usize {
        let stat = std::fs::read_to_string("/proc/thread-self/stat").unwrap();
        let fields = stat.rsplit(')').next().unwrap();
        fields.split_whitespace().nth(7).unwrap().parse().unwrap()
    };
    let base = Store::new().freeze();
    let parts = || {
        let mut l = base.local();
        l.mk_name_str(NameId::ANONYMOUS, "u");
        let mut parts = LocalParts::default();
        l.leave(&mut parts);
        parts
    };
    let all: Vec<_> = (0..1000).map(|_| parts()).collect();
    let before = faults();
    drop(all);
    let more = faults() - before;
    assert!(more < 1000, "{more} page faults");
}

/// spec 014 FR15: a store frozen and thawed around each check (as `lean` checks a file, one
/// declaration at a time) keeps its index through both: what any round interned is found
/// again by the frozen store's lookups, through an overlay on it, and by the thawed store's
/// interning, with the ids it had.
#[test]
fn a_store_keeps_its_index_across_freezes_and_thaws() {
    let mut store = Store::new();
    let mut made: Vec<(String, NameId, ExprId)> = Vec::new();
    for round in 0..4u32 {
        let mut b = store.builder();
        for (s, n, e) in &made {
            let n2 = b.mk_name_from_dotted(s);
            assert_eq!(n2, *n, "round {round}: the thawed store's name {s}");
            let l = b.mk_param(n2);
            assert_eq!(
                b.mk_sort(l),
                *e,
                "round {round}: the thawed store's sort of {s}"
            );
        }
        let s = format!("Round{round}.x");
        let n = b.mk_name_from_dotted(&s);
        let l = b.mk_param(n);
        let e = b.mk_sort(l);
        made.push((s, n, e));
        b.give_back();
        let frozen = store.freeze();
        {
            let mut local = frozen.local();
            for (s, n, e) in &made {
                let n2 = local.mk_name_from_dotted(s);
                assert_eq!(n2, *n, "round {round}: the frozen store's name {s}");
                let l = local.mk_param(n2);
                assert_eq!(
                    local.mk_sort(l),
                    *e,
                    "round {round}: the frozen store's sort of {s}"
                );
            }
        }
        store = frozen
            .thaw()
            .unwrap_or_else(|_| panic!("a store built in memory thaws"));
    }
}

/// Terms of every kind, some thousand for each `some`: names, texts, levels, lists of them, numbers of any size, binders with their names, metadata and syntax. Of two lists that share a number the terms are the same.
fn terms_of(b: &mut impl TermsMut, some: std::ops::Range<u32>) -> Vec<(Vec<u32>, String)> {
    let mut all = Vec::new();
    for i in some {
        let n = b.mk_name_from_dotted(&format!("A.x{i}"));
        let long = b.mk_name_num_of(n, &Natural::from_limbs(vec![u64::from(i), 1]));
        let (u, v) = (b.mk_param(n), b.mk_level_mvar(long));
        let l = b.mk_max(u, v);
        let ls = b.intern_levels(&[l, u]);
        let (c, s) = (b.mk_const(n, ls), b.mk_sort(l));
        let text = b.mk_str_lit(&format!("text {i}"));
        let big = b.mk_nat_lit(&Natural::from_limbs(vec![1, u64::from(i) + 1]));
        let small = b.mk_nat_small(u64::from(i));
        let info = [BinderInfo::Default, BinderInfo::Implicit][i as usize % 2];
        let x = b.mk_bvar(i % 3);
        let (lam, pi) = (b.mk_lam(n, s, x, info), b.mk_pi(long, s, x, info));
        let app = b.mk_apps(c, &[text, big, small, lam, pi]);
        let let_ = b.mk_let(n, s, app, x, i % 2 == 0);
        let syn = b.intern_syntax(SyntaxNode::Missing);
        let kvs = vec![
            (n, DataValue::Nat(NatValue::Small(i.into()))),
            (n, DataValue::Syntax(syn)),
        ];
        let m = b.intern_mdata(KVMap(kvs));
        let marked = b.mk_mdata(m, let_);
        let proj = b.mk_proj(n, i, marked);
        let exprs = [c, s, text, big, small, x, lam, pi, app, let_, marked, proj];
        let numbers = exprs.iter().map(|e| e.0).chain([n.0, long.0, l.0, ls.0]);
        // (what each says by itself, without a number: its kind, its flags, its hash, its texts)
        let read = exprs.map(|e| (b.expr(e).kind(), b.expr(e).flags(), b.expr_leaf_hash(e)));
        let of_text = |e| match b.expr_view(e) {
            ExprView::Str(s) => b.str(s).to_owned(),
            ExprView::Nat(NatValue::Big(n)) => format!("{:?}", b.nat(n)),
            v => format!("{:?}", std::mem::discriminant(&v)),
        };
        let texts = [
            of_text(text),
            of_text(big),
            b.name_to_string(long),
            b.name_to_string(n),
        ];
        let read = (read, texts);
        all.push((numbers.collect(), format!("{read:?}")));
    }
    all
}

/// spec 014 FR118: no store begins with one that doesn't find its own terms, whose index was put off (DEC-15): each of them would get a second number. Nor is the index of one put off that begins with another's: it would
/// find none of that one's.
#[test]
fn no_index_is_put_off_beneath_another_store() {
    let put_off = |store: Store| {
        let bulk = store.bulk_exprs(2, false);
        let w = bulk.writer();
        for (id, kind) in [(0, ExprKind::BVar), (1, ExprKind::App)] {
            let node = RawExpr {
                kind,
                bits: 0,
                a: 0,
                b: 0,
                c: 0,
                d: 0,
            };
            assert!(w.claim_write(id, node));
        }
        let held = w.finish().expect("one range").expect("ids claimed");
        assert!(bulk.publish(held.written()));
        drop(bulk);
        store.bulk_build_exprs(0, 2).expect("built");
        store.bulk_publish_exprs_unindexed(2);
        store.freeze_deferring_expr_index(2)
    };
    let refused = |f: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err();
    let late = Arc::new(put_off(Store::new()));
    assert!(refused(&|| drop(Store::on(&late))));
    assert!(refused(&|| drop(Store::going_on(&late))));
    let whole = Arc::new(Store::new().freeze());
    assert!(refused(&|| drop(
        Store::on(&whole).freeze_deferring_expr_index(0)
    )));
    assert!(refused(&|| drop(
        Store::going_on(&whole).freeze_deferring_expr_index(0)
    )));
    // (what is right goes on being so)
    assert!(!refused(&|| drop(Store::on(&whole))));
    assert!(!refused(&|| drop(Store::going_on(&whole))));
}

/// spec 014 FR118: a store that begins with another one's terms has each of them by the number that it has there, and gives one that's in neither yet a number of its own, for each kind of term. So it answers as one store that made all
/// of them does, for the thread that asks for one, for an overlay over it, and once it was frozen and thawed. And whoever else begins with the same terms isn't told of these, nor is the one that they were taken from.
#[test]
fn a_store_that_begins_with_anothers_terms_has_each_of_them_once() {
    let first = Store::new();
    let theirs = terms_of(&mut first.builder(), 0..900);
    let first = Arc::new(first.freeze());
    let made = first.expr_capacity();
    for goes_on in [false, true] {
        let store = match goes_on {
            true => Store::going_on(&first),
            false => Store::on(&first),
        };
        let mut b = store.builder();
        assert_eq!(terms_of(&mut b, 0..900), theirs);
        let own = terms_of(&mut b, 700..1500);
        assert_eq!(own[..200], theirs[700..]);
        let new = |numbers: &[u32]| {
            numbers
                .iter()
                .all(|n| theirs.iter().all(|t| !t.0.contains(n)))
        };
        // (a variable is the same term in all of them)
        assert!(own[200..].iter().all(|(numbers, _)| new(&numbers[..5])));
        assert_eq!(terms_of(&mut b, 700..1500), own);
        b.give_back();
        let store = store.freeze();
        assert_eq!(terms_of(&mut store.local(), 700..1500), own, "an overlay");
        assert!(store.own_exprs() > 0 && store.expr_capacity() > made);
        // (what it says of each is what a store says that has nothing else)
        let alone = terms_of(&mut Store::new().builder(), 700..1500);
        assert!(alone.iter().map(|t| &t.1).eq(own.iter().map(|t| &t.1)));
        let again = store
            .thaw()
            .unwrap_or_else(|_| panic!("a store made in memory"));
        assert_eq!(terms_of(&mut again.builder(), 700..1500), own, "thawed");
        drop(again);
    }
    // (the terms that others added are nobody's here, and those that they began with are as they were: the texts, too, which the store owns)
    assert_eq!(first.expr_capacity(), made);
    assert_eq!(terms_of(&mut first.local(), 0..900), theirs);
    let nobodys = first.local().mk_name_from_dotted("A.x1200");
    assert!(nobodys.is_local());
}

/// spec 014 FR118: versions one after another, each with some terms more, as whoever reads for all makes them, while threads begin a store with each, add their own to it and let go of it. Each term has the number that the first
/// version with it gave it, wherever it's asked for, and none lies where another one's is. The versions go in any order: a store keeps those that it begins with.
#[test]
fn versions_follow_one_another_beside_stores_that_began_with_them() {
    let mut versions = vec![Arc::new(Store::new().freeze())];
    let mut made = Vec::new();
    for v in 0..6u32 {
        let next = Store::going_on(versions.last().expect("one"));
        let mut b = next.builder();
        made.extend(terms_of(&mut b, 100 * v..100 * v + 100));
        b.give_back();
        versions.push(Arc::new(next.freeze()));
    }
    slean_base::sync::scope(|s| {
        for t in 0..8usize {
            let (versions, made) = (&versions, &made);
            s.spawn(move || {
                for round in 0..20 {
                    let v = 1 + (t + round) % 6;
                    let mut store = Store::on(&versions[v]);
                    let its = 100 * v as u32;
                    for some in [0..its, 5000..5010, 100..its + 50, 5000..5020] {
                        let many = some.len();
                        let mut b = store.builder();
                        let all = terms_of(&mut b, some.clone());
                        b.give_back();
                        let known = made[..its as usize].iter().skip(some.start as usize);
                        let known: Vec<_> = known.take(many).collect();
                        assert!(
                            known
                                .into_iter()
                                .eq(all.iter().take(its.saturating_sub(some.start) as usize))
                        );
                        store = store
                            .freeze()
                            .thaw()
                            .unwrap_or_else(|_| panic!("in memory"));
                    }
                }
            });
        }
    });
    // (the last one lives as long as somebody begins with it)
    let last = Store::on(&versions[6]);
    versions.clear();
    assert_eq!(terms_of(&mut last.builder(), 0..600), made);
}
