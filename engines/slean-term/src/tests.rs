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
        hash::lean_mix_hash(hash::ANONYMOUS_NAME_HASH, hash::lean_string_hash("Nat")),
        hash::lean_string_hash("add"),
    );
    assert_eq!(b.name_hash(add), expect);
    assert_eq!(b.name_to_string(add), "Nat.add");
    let n = b.mk_name_from_dotted("_private.0.x");
    assert_eq!(b.name_to_string(n), "_private.0.x");
    assert!(matches!(
        b.name_view(b.name_view(n).prefix()),
        NameView::Num(_, 0)
    ));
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
    assert_eq!(b.expr(lam).binder_info(), BinderInfo::Implicit);
    // Binder info and names are part of identity.
    let lam2 = b.mk_lam(x, s, app, BinderInfo::Default);
    assert_ne!(lam, lam2);
    let y = b.mk_name_from_dotted("y");
    assert_ne!(lam, b.mk_lam(y, s, app, BinderInfo::Implicit));
    assert_eq!(lam, b.mk_lam(x, s, app, BinderInfo::Implicit));
    let f = b.mk_fvar(FVarId(7));
    assert!(b.expr(f).has_fvar());
    let big = b.mk_nat_from_limbs(&[1, 2]);
    let big2 = b.mk_nat_lit(&nat_from_limbs(&[1, 2]));
    assert_eq!(big, big2);
    assert!(matches!(b.expr_view(big), ExprView::NatBig(_)));
    let small = b.mk_nat_from_limbs(&[5, 0, 0]);
    assert_eq!(b.expr_view(small), ExprView::NatSmall(5));
    let lit = b.mk_str_lit("héllo");
    match b.expr_view(lit) {
        ExprView::Str(s) => assert_eq!(b.str(s), "héllo"),
        other => panic!("{other:?}"),
    }
}

#[test]
fn hashes_do_not_depend_on_ids_or_order() {
    let build = |order: bool| {
        let store = Store::new();
        let mut b = store.builder();
        if order {
            b.mk_name_from_dotted("Unrelated.stuff");
            b.mk_bvar(42);
        }
        let n = b.mk_name_from_dotted("Nat");
        let c = b.mk_const(n, LevelsId::EMPTY);
        let x = b.mk_name_from_dotted("x");
        let v = b.mk_bvar(0);
        let e = b.mk_pi(x, c, v, BinderInfo::Default);
        b.expr(e).hash()
    };
    assert_eq!(build(false), build(true));
}

#[test]
fn concurrent_interning_agrees() {
    let store = Arc::new(Store::new());
    let threads: Vec<_> = (0..8)
        .map(|t| {
            let store = store.clone();
            std::thread::spawn(move || {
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
    let n7 = b.intern_name(NameView::Num(x, 7));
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
    let big = b.mk_nat_from_limbs(&[1, 2]);
    let lit = b.mk_str_lit("héllo");
    let inner = b.mk_app(body, lit);
    let l2 = b.mk_let(x, s, big, inner, false);
    let _ = b.mk_proj(c, 1, l2);
    b.give_back();
    drop(b);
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
        fn name_hash(&self, n: NameId) -> u64 {
            self.names[n.0 as usize].hash()
        }
        fn level_info(&self, l: LevelId) -> (u64, u8) {
            self.levels[l.0 as usize]
        }
        fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
            levels_hash_flags_with(self.t.levels(ls).iter().map(|l| self.levels[l.0 as usize]))
        }
        fn str_hash(&self, s: StrId) -> u64 {
            hash::lean_string_hash(self.t.str(s))
        }
        fn nat_hash(&self, n: NatId) -> u64 {
            big_nat_hash(self.t.nat(n))
        }
        fn mdata_hash(&self, m: MDataId) -> u64 {
            self.t.mdata_hash(m)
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
        assert_eq!(n.to_le_bytes(), stored.to_le_bytes(), "name {i}");
        r.names.push(n);
    }
    for i in 0..counts.levels {
        let stored = *f.level(LevelId(i));
        let l = LevelNode::build(
            stored.view(),
            |c| r.levels[c.0 as usize],
            |n| r.names[n.0 as usize].hash(),
        );
        assert_eq!(l.to_le_bytes(), stored.to_le_bytes(), "level {i}");
        let flags = (if l.has_param() { LEVEL_HAS_PARAM } else { 0 })
            | (if l.has_mvar() { LEVEL_HAS_MVAR } else { 0 });
        r.levels.push((l.hash(), flags));
    }
    for i in 0..counts.exprs {
        let stored = *f.expr(ExprId(i));
        let e = ExprNode::build(f.expr_view(ExprId(i)), &r);
        assert_eq!(e.to_le_bytes(), stored.to_le_bytes(), "expr {i}");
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
    memo(&mut l).insert(s, k, &ps, &ls, r);
    assert_eq!(memo(&mut l).get(s, k, &ps, &ls), Some(r));
    // Another kind, other levels, other parameters: none kept.
    assert_eq!(memo(&mut l).get(s, Subst::LParams(true), &ps, &ls), None);
    assert_eq!(memo(&mut l).get(s, Subst::MetaLParams, &ps, &ls), None);
    assert_eq!(memo(&mut l).get(s, k, &ps, &[LevelId::ZERO.raw()]), None);
    assert_eq!(memo(&mut l).get(s, k, &[], &ls), None);
    // A term's bound variables by terms, apart from the levels.
    let b0 = l.mk_bvar(0);
    memo(&mut l).insert(b0, Subst::Rev, &[r.raw()], &[], r);
    assert_eq!(memo(&mut l).get(b0, Subst::Rev, &[r.raw()], &[]), Some(r));
    assert_eq!(memo(&mut l).get(b0, Subst::Rev, &[s.raw()], &[]), None);
    // Kept with the overlay's parts for its next session.
    let parts = l.into_parts();
    let mut l = Local::from_parts(&base, parts);
    assert_eq!(memo(&mut l).get(s, k, &ps, &ls), Some(r));
    // Its terms cleared, the results (which may be its terms) go with them.
    l.clear_terms();
    assert_eq!(memo(&mut l).get(s, k, &ps, &ls), None);
    assert_eq!(memo(&mut l).get(b0, Subst::Rev, &[r.raw()], &[]), None);
}
