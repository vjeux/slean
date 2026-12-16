//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Proof.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0), part one: the proof terms of cutsat's
//! justifications (`EqCnstr`/`DvdCnstr`/`LeCnstr`/`DiseqCnstr`/`CooperSplit`/`UnsatProof`
//! `toExprProof`), the multiplication/division/modulo/power equalities, and the `ProofM`
//! helpers (epochs, variable lookup, the pointer-keyed cache, the per-epoch declarations).
//! `withProofContext`, `mkContext`, `mkRingContext` (which bind the declarations as `let`s), and
//! `collectDecVars` stay Lean's.
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: declarations get fresh free
//! variables in that order.
//!
//! Safe code over IR's `CutsatProofM` handle, lean-types views and lean-containers, calling
//! compiled Lean through lean-calls; entries from export!.

use super::util::{
    at, denote_poly, dvd_throw_unexpected, eq_throw_unexpected, gcd_coeffs_prime, get, idx,
};
use crate::handles::{Res, meta, panic_m, throw_error, trace};
use crate::meta_calls::mk_eq_refl;
use slean_init::arith::init::data::int::linear as poly_ops;
use lean_containers::key::Instances;
use lean_containers::{HashMapExt, PersistentArrayExt, PersistentHashMapExt};
use lean_obj::{Int, LArray, LString, Nat, Value};
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{MulEqProof, MulEqProofView};
slean_version::if_ge_4_36! {
    use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::EpochDecls;
}
slean_version::if_lt_4_36! {
    #[derive(Clone)]
    struct EpochDecls {
        var_decls: HashMap<Nat, Expr>,
        poly_decls: HashMap<Poly, Expr>,
        expr_decls: HashMap<lean_types::init::data::int::linear::Expr, Expr>,
    }
    impl EpochDecls {
        fn mk(
            var_decls: HashMap<Nat, Expr>,
            poly_decls: HashMap<Poly, Expr>,
            expr_decls: HashMap<lean_types::init::data::int::linear::Expr, Expr>,
        ) -> Self {
            Self { var_decls, poly_decls, expr_decls }
        }
        fn var_decls(&self) -> &HashMap<Nat, Expr> { &self.var_decls }
        fn poly_decls(&self) -> &HashMap<Poly, Expr> { &self.poly_decls }
        fn expr_decls(&self) -> &HashMap<lean_types::init::data::int::linear::Expr, Expr> { &self.expr_decls }
        fn with_var_decls(mut self, v: HashMap<Nat, Expr>) -> Self { self.var_decls = v; self }
        fn with_poly_decls(mut self, v: HashMap<Poly, Expr>) -> Self { self.poly_decls = v; self }
        fn with_expr_decls(mut self, v: HashMap<lean_types::init::data::int::linear::Expr, Expr>) -> Self { self.expr_decls = v; self }
    }
}
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplit, CooperSplitProofView, DiseqCnstr, DiseqCnstrProofView, DvdCnstr,
    DvdCnstrProofView, EqCnstr, EqCnstrProofView, LeCnstr, LeCnstrProofView, UnsatProof,
    UnsatProofView,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CutsatProofM, GoalM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, Option as LOption, Prod};
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_sym::arith::to_expr::{int_to_expr, nat_to_expr};
use slean_sym::expr_match::safe::{app_of, spine};
use slean_sym::name;

name! {
    LINEAR = "Int.Internal.Linear",
    NORM_INT = "Lean.Grind.CommRing.norm_int",
    TO_NAT_NONNEG = "Nat.ToInt.toNat_nonneg",
    EQ_REFL = "Eq.refl",
    INT = "Int",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    CLS_PROOF = "grind.debug.lia.proof",
    H = "h",
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof";

type PM<'a> = CutsatProofM<'a>;
type Vars = PersistentArray<Expr>;
type VarMap = PersistentHashMap<ExprPtr, Nat>;

/// `Int.Internal.Linear.<s>`.
fn lin(s: &str) -> Expr {
    Expr::r#const(
        Name::str(LINEAR.get().clone(), LString::new(s)),
        List::nil(),
    )
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn refl_true() -> Expr {
    slean_data::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

fn goal<'b, 'a>(m: &'b mut PM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut().inner_mut()
}

/// `getContext` (private): the variable context of the current epoch.
fn get_context(m: &mut PM<'_>) -> Res<Expr> {
    let ctx = m.ctx();
    slean_version::if_else_ge_4_36!({
        match idx_opt(ctx.epoch()).and_then(|e| ctx.ctxs().get(e)) {
            Some(c) => Ok(c.clone()),
            None => panic_m("PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds"),
        }
    } else {
        Ok(if ctx.unordered() { ctx.ctx_prime().clone() } else { ctx.ctx().clone() })
    })
}

fn idx_opt(n: &Nat) -> Option<usize> {
    n.to_small()
}

/// `withPrevEpoch k` (private): `k` in the epoch before the current one.
fn with_prev_epoch<R>(m: &mut PM<'_>, k: impl FnOnce(&mut PM<'_>) -> Res<R>) -> Res<R> {
    slean_version::if_else_ge_4_36!({
        {
            let c = m.ctx().clone();
            let e = c.epoch().sub(&Nat::small(1));
            let c2 = c.with_epoch(e);
            m.with_ctx(&c2, |m| k(m))
        }
    } else {
        {
            let c = m.ctx().clone().with_unordered(true);
            m.with_ctx(&c, |m| k(m))
        }
    })
}

/// `getCurrVars` (private).
fn get_curr_vars(m: &mut PM<'_>) -> Res<Vars> {
    let s = get(goal(m))?;
    slean_version::if_else_ge_4_36!({
        {
            let epoch = m.ctx().epoch().clone();
            let history = PersistentArray::<Prod<Vars, VarMap>>::cast_ref(s.vars_history()).clone();
            if epoch == Nat::small(PersistentArrayExt::size(&history)) {
                Ok(Vars::cast_ref(s.vars()).clone())
            } else {
                Ok(at(&history, idx(&epoch)).fst().clone())
            }
        }
    } else {
        Ok(Vars::cast_ref(if m.ctx().unordered() {
            s.vars_prime()
        } else {
            s.vars()
        })
        .clone())
    })
}

/// `getVarMap` (private).
fn get_var_map(m: &mut PM<'_>) -> Res<VarMap> {
    let s = get(goal(m))?;
    slean_version::if_else_ge_4_36!({
        {
            let epoch = m.ctx().epoch().clone();
            let history = PersistentArray::<Prod<Vars, VarMap>>::cast_ref(s.vars_history()).clone();
            if epoch == Nat::small(PersistentArrayExt::size(&history)) {
                Ok(VarMap::cast_ref(s.var_map()).clone())
            } else {
                Ok(at(&history, idx(&epoch)).snd().clone())
            }
        }
    } else {
        Ok(VarMap::cast_ref(if m.ctx().unordered() {
            s.var_map_prime()
        } else {
            s.var_map()
        })
        .clone())
    })
}

/// `getVarOf e` (private).
fn get_var_of(m: &mut PM<'_>, e: &Expr) -> Res<Nat> {
    let vm = get_var_map(m)?;
    match vm.find(&ExprPtr::mk(e.clone())) {
        Some(x) => Ok(x.clone()),
        None => throw_error(
            goal(m),
            m!(
                "`grind` internal error, missing cutsat variable",
                indent_expr(e)
            ),
        ),
    }
}

type Cache = HashMap<Boxed<u64>, Expr>;

/// `caching c k` (private): `k`'s proof, cached by `c`'s address (`ptrAddrUnsafe c >>> 2`).
fn caching(
    m: &mut PM<'_>,
    c: &lean_obj::Obj,
    k: impl FnOnce(&mut PM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let addr = Boxed::new((c.addr() as u64) >> 2);
    if let Some(h) = m.inner_mut().with_state(|s| s.cache().get(&addr).cloned()) {
        return Ok(h);
    }
    let h = k(m)?;
    let h2 = h.clone();
    // In place: the cache (a `Std.HashMap`) taken out of the exclusive state, not cloned (a
    // shared `Std.HashMap` insert copies the whole map).
    m.inner_mut().state().update(move |s| {
        slean_core::rt::fields::modify_field(
            s,
            0,
            |s| lean_obj::Value::as_obj(s.cache()),
            |c| lean_obj::Value::into_obj(Cache::from_obj(c).insert(addr, h2)),
        )
    });
    Ok(h)
}

fn fresh_fvar(m: &mut PM<'_>) -> Expr {
    let id: FVarId = slean_meta::basic::MetaOps::mk_fresh_fvar_id(meta(goal(m)));
    Expr::fvar(id)
}

/// The epoch's declarations, the decl map projected by `proj` holding `a` (by `ops`), or a fresh
/// free variable declared for it (`declareInEpoch proj upd a`).
fn declare_in_epoch(
    m: &mut PM<'_>,
    a: &lean_obj::Obj,
    find: impl Fn(&EpochDecls) -> Option<Expr>,
    insert: impl FnOnce(EpochDecls, Expr) -> EpochDecls,
) -> Res<Expr> {
    slean_version::if_else_ge_4_36!({
        {
            let epoch = idx(m.ctx().epoch());
            let ds = m.inner_mut().with_state(|s| s.decls().get(epoch).cloned());
            let Some(ds) = ds else {
                return panic_m("PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds");
            };
            if let Some(x) = find(&ds) {
                return Ok(x);
            }
            let _ = a;
            let x = fresh_fvar(m);
            let x2 = x.clone();
            m.inner_mut().state().update(move |s| {
                let mut decls: Vec<EpochDecls> = s.decls().iter().cloned().collect();
                if let Some(d) = decls.get_mut(epoch) {
                    *d = insert(d.clone(), x2);
                }
                s.with_decls(LArray::from_vec(decls))
            });
            Ok(x)
        }
    } else {
        {
            let unordered = m.ctx().unordered();
            let ds = m.inner_mut().with_state(|s| {
                if unordered {
                    EpochDecls::mk(
                        s.var_decls_prime().clone(),
                        s.poly_decls_prime().clone(),
                        s.expr_decls_prime().clone(),
                    )
                } else {
                    EpochDecls::mk(
                        s.var_decls().clone(),
                        s.poly_decls().clone(),
                        s.expr_decls().clone(),
                    )
                }
            });
            if let Some(x) = find(&ds) {
                return Ok(x);
            }
            let _ = a;
            let x = fresh_fvar(m);
            let d2 = insert(ds, x.clone());
            m.inner_mut().state().update(move |s| {
                if unordered {
                    s.with_var_decls_prime(d2.var_decls)
                        .with_poly_decls_prime(d2.poly_decls)
                        .with_expr_decls_prime(d2.expr_decls)
                } else {
                    s.with_var_decls(d2.var_decls)
                        .with_poly_decls(d2.poly_decls)
                        .with_expr_decls(d2.expr_decls)
                }
            });
            Ok(x)
        }
    })
}

fn poly_ops_instances() -> (lean_obj::Obj, lean_obj::Obj) {
    (
        slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY
            .get()
            .as_obj()
            .clone(),
        crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN
            .get()
            .as_obj()
            .clone(),
    )
}

fn expr_ops_instances() -> (lean_obj::Obj, lean_obj::Obj) {
    (
        slean_init::lean_globals::init::data::int::linear::INST_B_EQ_EXPR
            .get()
            .as_obj()
            .clone(),
        crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::proof::INST_HASHABLE_EXPR_LEAN
            .get()
            .as_obj()
            .clone(),
    )
}

/// `find` in a `Std.HashMap` through Lean's `BEq`/`Hashable` instances.
fn raw_find(
    map: &lean_obj::Obj,
    k: &lean_obj::Obj,
    inst: &(lean_obj::Obj, lean_obj::Obj),
) -> Option<Expr> {
    let ops = Instances {
        beq: &inst.0,
        hash: &inst.1,
    };
    lean_containers::hash_map::raw::find_entry(&ops, map, k).map(|(_, v)| Expr::cast_ref(v).clone())
}

fn raw_insert(
    map: lean_obj::Obj,
    k: lean_obj::Obj,
    v: Expr,
    inst: &(lean_obj::Obj, lean_obj::Obj),
) -> lean_obj::Obj {
    let ops = Instances {
        beq: &inst.0,
        hash: &inst.1,
    };
    lean_containers::hash_map::raw::insert(&ops, map, k, v.into_obj(), true)
}

/// `mkVarDecl x` (private).
fn mk_var_decl(m: &mut PM<'_>, x: &Nat) -> Res<Expr> {
    let x2 = x.clone();
    declare_in_epoch(
        m,
        x.as_obj(),
        |ds| ds.var_decls().get(x).cloned(),
        move |ds, v| {
            let mp = ds.var_decls().clone().insert(x2, v);
            ds.with_var_decls(mp)
        },
    )
}

/// `mkPolyDecl p` (private).
fn mk_poly_decl(m: &mut PM<'_>, p: &Poly) -> Res<Expr> {
    let inst = poly_ops_instances();
    let p2 = p.clone();
    declare_in_epoch(
        m,
        p.as_obj(),
        |ds| raw_find(ds.poly_decls().as_obj(), p.as_obj(), &inst),
        |ds, v| {
            let mp = raw_insert(
                ds.poly_decls().as_obj().clone(),
                p2.into_obj(),
                v,
                &poly_ops_instances(),
            );
            ds.with_poly_decls(lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(mp))
        },
    )
}

/// `mkExprDecl e` (private).
fn mk_expr_decl(m: &mut PM<'_>, e: &lean_types::init::data::int::linear::Expr) -> Res<Expr> {
    let inst = expr_ops_instances();
    let e2 = e.clone();
    declare_in_epoch(
        m,
        e.as_obj(),
        |ds| raw_find(ds.expr_decls().as_obj(), e.as_obj(), &inst),
        |ds, v| {
            let mp = raw_insert(
                ds.expr_decls().as_obj().clone(),
                e2.into_obj(),
                v,
                &expr_ops_instances(),
            );
            ds.with_expr_decls(lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(mp))
        },
    )
}

/// `mkRingPolyDecl p` / `mkRingExprDecl e` (private, `declare!`): one declaration per ring
/// polynomial or expression, across epochs.
fn mk_ring_decl(m: &mut PM<'_>, k: &lean_obj::Obj, poly: bool) -> Res<Expr> {
    use lean_calls::init::grind::ring::comm_solver as cs;
    let inst = if poly {
        (
            cs::INST_B_EQ_POLY.get().as_obj().clone(),
            cs::INST_HASHABLE_POLY.get().as_obj().clone(),
        )
    } else {
        (
            cs::INST_B_EQ_EXPR.get().as_obj().clone(),
            cs::INST_HASHABLE_EXPR.get().as_obj().clone(),
        )
    };
    let found = m.inner_mut().with_state(|s| {
        let map = if poly {
            s.ring_poly_decls().as_obj().clone()
        } else {
            s.ring_expr_decls().as_obj().clone()
        };
        raw_find(&map, k, &inst)
    });
    if let Some(x) = found {
        return Ok(x);
    }
    let x = fresh_fvar(m);
    let (k2, x2) = (k.clone(), x.clone());
    m.inner_mut().state().update(move |s| {
        if poly {
            let mp = raw_insert(s.ring_poly_decls().as_obj().clone(), k2, x2, &inst);
            s.with_ring_poly_decls(
                lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(mp),
            )
        } else {
            let mp = raw_insert(s.ring_expr_decls().as_obj().clone(), k2, x2, &inst);
            s.with_ring_expr_decls(
                lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(mp),
            )
        }
    });
    Ok(x)
}

/// `Grind.CommRing.norm_int rctx (re) (rp) eagerReflBoolTrue` of a `commRingNorm` step.
fn ring_norm(
    m: &mut PM<'_>,
    e: &lean_types::init::grind::ring::comm_solver::Expr,
    p: &lean_types::init::grind::ring::comm_solver::Poly,
) -> Res<Expr> {
    let rctx = m.ctx().ring_ctx().clone();
    let re = mk_ring_decl(m, e.as_obj(), false)?;
    let rp = mk_ring_decl(m, p.as_obj(), true)?;
    Ok(apps(
        Expr::r#const(NORM_INT.get().clone(), List::nil()),
        [rctx, re, rp, refl_true()],
    ))
}

/// `DvdCnstr.get_d_a c` (private).
fn dvd_get_d_a(g: &mut GoalM<'_>, c: &DvdCnstr) -> Res<(Int, Int)> {
    let d = c.d().clone();
    let PolyView::Add { k, .. } = c.p().view() else {
        dvd_throw_unexpected(g, c.clone())?;
        return Ok((d, Int::from_i64(0)));
    };
    Ok((d, k.clone()))
}

/// `Poly.denoteExprUsingCurrVars p` (private).
fn denote_expr_using_curr_vars(m: &mut PM<'_>, p: &Poly) -> Res<Expr> {
    let vars = get_curr_vars(m)?;
    Ok(denote_poly(&vars, p))
}

fn i(k: &Int) -> Expr {
    int_to_expr(k)
}

/// `cs.find? fun (e', _, _) => e' == e` for `mkMulEqProof.goVar`.
fn find_mul_cnstr(cs: &LArray<Prod<Expr, Prod<Int, EqCnstr>>>, e: &Expr) -> Option<(Int, EqCnstr)> {
    cs.iter()
        .find(|t| lean_glue::instances::lean_expr_eqv(t.fst().obj(), e.obj()))
        .map(|t| (t.snd().fst().clone(), t.snd().snd().clone()))
}

/// `mkMulEqProof x a? cs c'` (private).
fn mk_mul_eq_proof(
    m: &mut PM<'_>,
    x: &Nat,
    a: &LOption<Expr>,
    cs: &LArray<Prod<Expr, Prod<Int, EqCnstr>>>,
    c2: &EqCnstr,
) -> Res<Expr> {
    let vars = get_curr_vars(m)?;
    let ex = at(&vars, idx(x));
    let h = mul_go(m, a, cs, &ex)?;
    match h.view() {
        MulEqProofView::Const { k, h } => {
            let (k, h) = (k.clone(), h.clone());
            let ctx = get_context(m)?;
            let xv = mk_var_decl(m, x)?;
            let pd = mk_poly_decl(m, c2.p())?;
            Ok(apps(lin("of_var_eq"), [ctx, xv, i(&k), pd, refl_true(), h]))
        }
        MulEqProofView::MulVar { k, a: av, h } => {
            let (k, av, h) = (k.clone(), av.clone(), h.clone());
            let same = matches!(a.get(), Some(a0) if lean_glue::instances::lean_expr_eqv(a0.obj(), av.obj()));
            if !same {
                panic_m::<()>(&format!(
                    "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.mkMulEqProof {MODULE}:248:4: assertion violation: a? == some a\n    "
                ))?;
            }
            let y = get_var_of(m, &av)?;
            let ctx = get_context(m)?;
            let xv = mk_var_decl(m, x)?;
            let yv = mk_var_decl(m, &y)?;
            let pd = mk_poly_decl(m, c2.p())?;
            Ok(apps(
                lin("of_var_eq_mul"),
                [ctx, xv, i(&k), yv, pd, refl_true(), h],
            ))
        }
        MulEqProofView::None => throw_error(
            goal(m),
            m!(
                "`grind` internal error, cutsat failed to construct proof for multiplication equality"
            ),
        ),
    }
}

/// `mkMulEqProof.goVar e` (private).
fn mul_go_var(
    m: &mut PM<'_>,
    a: &LOption<Expr>,
    cs: &LArray<Prod<Expr, Prod<Int, EqCnstr>>>,
    e: &Expr,
) -> Res<MulEqProof> {
    if matches!(a.get(), Some(a0) if lean_glue::instances::lean_expr_eqv(a0.obj(), e.obj())) {
        return Ok(MulEqProof::mul_var(
            Int::from_i64(1),
            e.clone(),
            Expr::app(lin("eq_one_mul"), e.clone()),
        ));
    }
    let Some((k, c)) = find_mul_cnstr(cs, e) else {
        return Ok(MulEqProof::none());
    };
    let x = get_var_of(m, e)?;
    let ctx = get_context(m)?;
    let xv = mk_var_decl(m, &x)?;
    let pd = mk_poly_decl(m, c.p())?;
    let hc = eq_to_expr_proof(m, c)?;
    let h = apps(lin("var_eq"), [ctx, xv, i(&k), pd, refl_true(), hc]);
    Ok(MulEqProof::r#const(k, h))
}

fn mul_const(p: &MulEqProof) -> Option<(Int, Expr)> {
    match p.view() {
        MulEqProofView::Const { k, h } => Some((k.clone(), h.clone())),
        _ => None,
    }
}

/// `mkMulEqProof.go e` (private).
fn mul_go(
    m: &mut PM<'_>,
    a: &LOption<Expr>,
    cs: &LArray<Prod<Expr, Prod<Int, EqCnstr>>>,
    e: &Expr,
) -> Res<MulEqProof> {
    let (head, args) = spine(e);
    let Some([_, _, _, inst, x, y]) = app_of(&head, &args, HMUL.get(), 6) else {
        return mul_go_var(m, a, cs, e);
    };
    let (inst, x, y) = (inst.clone(), x.clone(), y.clone());
    if !slean_meta::inst_testers::exports::int_s_is_inst_h_mul_int(meta(goal(m)), inst)? {
        return mul_go_var(m, a, cs, e);
    }
    let zero = Int::from_i64(0);
    let ha = mul_go(m, a, cs, &x)?;
    if let Some((k, h)) = mul_const(&ha)
        && k == zero
    {
        return Ok(MulEqProof::r#const(
            zero,
            apps(lin("mul_eq_zero_left"), [x, y, h]),
        ));
    }
    let hb = mul_go(m, a, cs, &y)?;
    if let Some((k, h)) = mul_const(&hb)
        && k == zero
    {
        return Ok(MulEqProof::r#const(
            zero,
            apps(lin("mul_eq_zero_right"), [x, y, h]),
        ));
    }
    Ok(match (ha.view(), hb.view()) {
        (MulEqProofView::Const { k: k1, h: h1 }, MulEqProofView::Const { k: k2, h: h2 }) => {
            let k = k1.mul(k2);
            let h = apps(
                lin("mul_eq_kk"),
                [
                    x,
                    y,
                    i(k1),
                    i(k2),
                    i(&k),
                    h1.clone(),
                    h2.clone(),
                    refl_true(),
                ],
            );
            MulEqProof::r#const(k, h)
        }
        (MulEqProofView::Const { k: k1, h: h1 }, MulEqProofView::MulVar { k: k2, a: c, h: h2 }) => {
            let k = k1.mul(k2);
            let h = apps(
                lin("mul_eq_kkx"),
                [
                    x,
                    y,
                    i(k1),
                    i(k2),
                    c.clone(),
                    i(&k),
                    h1.clone(),
                    h2.clone(),
                    refl_true(),
                ],
            );
            MulEqProof::mul_var(k, c.clone(), h)
        }
        (MulEqProofView::MulVar { k: k1, a: c, h: h1 }, MulEqProofView::Const { k: k2, h: h2 }) => {
            let k = k1.mul(k2);
            let h = apps(
                lin("mul_eq_kxk"),
                [
                    x,
                    y,
                    i(k1),
                    c.clone(),
                    i(k2),
                    i(&k),
                    h1.clone(),
                    h2.clone(),
                    refl_true(),
                ],
            );
            MulEqProof::mul_var(k, c.clone(), h)
        }
        _ => MulEqProof::none(),
    })
}

/// The `a` and `b` of `F _ _ _ _ a b` (`let_expr`).
fn bin_args(e: &Expr, f: &Name) -> Option<(Expr, Expr)> {
    let (head, args) = spine(e);
    app_of(&head, &args, f, 6).map(|a| (a[4].clone(), a[5].clone()))
}

fn first_var(p: &Poly) -> Option<Nat> {
    match p.view() {
        PolyView::Add { v, .. } => Some(v.clone()),
        _ => None,
    }
}

/// `mkDivEqProof`/`mkModEqProof k y? c c'` (private).
fn mk_div_mod_eq_proof(
    m: &mut PM<'_>,
    k: &Int,
    y: &LOption<Nat>,
    c: &EqCnstr,
    c2: &EqCnstr,
    div: bool,
) -> Res<Expr> {
    let Some(x) = first_var(c2.p()) else {
        eq_throw_unexpected(goal(m), c2.clone())?;
        return Ok(refl_true());
    };
    let vars = get_curr_vars(m)?;
    let xe = at(&vars, idx(&x));
    let Some((a, b)) = bin_args(&xe, if div { HDIV.get() } else { HMOD.get() }) else {
        eq_throw_unexpected(goal(m), c2.clone())?;
        return Ok(refl_true());
    };
    let b_var = get_var_of(m, &b)?;
    let ctx = get_context(m)?;
    let bv = mk_var_decl(m, &b_var)?;
    let pd = mk_poly_decl(m, c.p())?;
    let hc = eq_to_expr_proof(m, c.clone())?;
    // `toExpr k` once: the compiled code's CSE shares it between `var_eq` and `div_eq`/`mod_eq`
    // (one object in the proof term, as the stock .olean's sharing has it).
    let ek = i(k);
    let h = apps(lin("var_eq"), [ctx, bv, ek.clone(), pd, refl_true(), hc]);
    let (name1, name2) = if div {
        ("div_eq", "div_eq'")
    } else {
        ("mod_eq", "mod_eq'")
    };
    if let Some(y) = y.get() {
        let h = apps(lin(name1), [a, b, ek, h]);
        let ctx = get_context(m)?;
        let xv = mk_var_decl(m, &x)?;
        let yv = mk_var_decl(m, y)?;
        let pd = mk_poly_decl(m, c2.p())?;
        return Ok(apps(
            lin("of_var_eq_var"),
            [ctx, xv, yv, pd, refl_true(), h],
        ));
    }
    let b2 = k.clone();
    let Some(a_val) = slean_meta::lit_values::exports::get_int_value_q(meta(goal(m)), a.clone())?
        .get()
        .cloned()
    else {
        let (decl, line) = if div {
            ("mkDivEqProof", 297)
        } else {
            ("mkModEqProof", 312)
        };
        return panic_m(&format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.{decl} {MODULE}:{line}:37: unreachable code has been reached"
        ));
    };
    let kk = if div {
        a_val.ediv(&b2)
    } else {
        a_val.emod(&b2)
    };
    // `toExpr k` (the quotient or remainder) once, shared by `div_eq'`/`mod_eq'` and
    // `of_var_eq` as in the compiled code; `toExpr b'` is a fresh one there too.
    let ekk = i(&kk);
    let h = apps(lin(name2), [a, b, i(&b2), ekk.clone(), h, refl_true()]);
    let ctx = get_context(m)?;
    let xv = mk_var_decl(m, &x)?;
    let pd = mk_poly_decl(m, c2.p())?;
    Ok(apps(lin("of_var_eq"), [ctx, xv, ekk, pd, refl_true(), h]))
}

fn int_type() -> Expr {
    Expr::r#const(INT.get().clone(), List::nil())
}

/// `mkPowEqProof ka ca? kb cb? c'` (private).
fn mk_pow_eq_proof(
    m: &mut PM<'_>,
    ka: &Int,
    ca: &LOption<EqCnstr>,
    kb: &Nat,
    cb: &LOption<EqCnstr>,
    c2: &EqCnstr,
) -> Res<Expr> {
    let Some(x) = first_var(c2.p()) else {
        eq_throw_unexpected(goal(m), c2.clone())?;
        return Ok(refl_true());
    };
    let vars = get_curr_vars(m)?;
    let xe = at(&vars, idx(&x));
    let Some((a, b)) = bin_args(&xe, HPOW.get()) else {
        eq_throw_unexpected(goal(m), c2.clone())?;
        return Ok(refl_true());
    };
    let one = List::from_vec(vec![lean_types::lean::level::Level::succ(
        lean_types::lean::level::Level::zero(),
    )]);
    let h1 = match ca.get() {
        Some(ca) => {
            let ctx = get_context(m)?;
            let av = get_var_of(m, &a)?;
            let avd = mk_var_decl(m, &av)?;
            let pd = mk_poly_decl(m, ca.p())?;
            let hc = eq_to_expr_proof(m, ca.clone())?;
            apps(lin("var_eq"), [ctx, avd, i(ka), pd, refl_true(), hc])
        }
        None => apps(
            Expr::r#const(EQ_REFL.get().clone(), one.clone()),
            [int_type(), slean_data::vocab::expr3::mk_int_lit(ka)],
        ),
    };
    let kb_int = kb.to_int();
    let h2 = match cb.get() {
        Some(cb) => {
            let r = super::nat::mk_nat_var(goal(m), b.clone())?;
            let b2 = r.fst().clone();
            let ctx = get_context(m)?;
            let bv = get_var_of(m, &b2)?;
            let bvd = mk_var_decl(m, &bv)?;
            let pd = mk_poly_decl(m, cb.p())?;
            let hc = eq_to_expr_proof(m, cb.clone())?;
            apps(lin("var_eq"), [ctx, bvd, i(&kb_int), pd, refl_true(), hc])
        }
        None => apps(
            Expr::r#const(EQ_REFL.get().clone(), one),
            [int_type(), slean_data::vocab::expr3::mk_int_lit(&kb_int)],
        ),
    };
    let k = int_pow(ka, kb);
    // `toExpr k` once, shared by `pow_eq` and `of_var_eq` as in the compiled code.
    let ek = i(&k);
    let h = apps(
        lin("pow_eq"),
        [a, b, i(ka), i(&kb_int), ek.clone(), h1, h2, refl_true()],
    );
    let ctx = get_context(m)?;
    let xv = mk_var_decl(m, &x)?;
    let pd = mk_poly_decl(m, c2.p())?;
    Ok(apps(lin("of_var_eq"), [ctx, xv, ek, pd, refl_true(), h]))
}

/// `EqCnstr.toExprProof c'` (`lean_cutsat_eq_cnstr_to_proof`, private `toExprProofImpl`).
pub fn eq_to_expr_proof(m: &mut PM<'_>, c2: EqCnstr) -> Res<Expr> {
    slean_version::if_4_35! { if true { return held_4_35_eq_to_expr_proof(m, c2); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let key = c2.as_obj().clone();
    caching(m, &key, |m| {
        let c3 = c2.clone();
        trace(goal(m), CLS_PROOF.get(), |g| {
            crate::arith::cutsat::util::eq_pp(g, c3)
        })?;
        let p2 = c2.p().clone();
        match c2.h().view() {
            EqCnstrProofView::Core0 { a, zero } => {
                crate::proof::mk_eq_proof(goal(m), a.clone(), zero.clone())
            }
            EqCnstrProofView::Core { a, b, p1, p2: q2 } => {
                let h = crate::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, p1)?;
                let d2 = mk_poly_decl(m, q2)?;
                let d3 = mk_poly_decl(m, &p2)?;
                Ok(apps(lin("eq_of_core"), [ctx, d1, d2, d3, refl_true(), h]))
            }
            EqCnstrProofView::CoreToInt {
                a,
                b,
                to_int_thm,
                lhs,
                rhs,
            } => {
                let he = crate::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
                let h = Expr::app(to_int_thm.clone(), he);
                let ctx = get_context(m)?;
                let el = mk_expr_decl(m, lhs)?;
                let er = mk_expr_decl(m, rhs)?;
                let d = mk_poly_decl(m, &p2)?;
                Ok(apps(lin("eq_norm_expr"), [ctx, el, er, d, refl_true(), h]))
            }
            EqCnstrProofView::Defn { e, e_prime } => {
                let x = get_var_of(m, e)?;
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, &x)?;
                let ed = mk_expr_decl(m, e_prime)?;
                let d = mk_poly_decl(m, &p2)?;
                let r = mk_eq_refl(meta(goal(m)), e.clone())?;
                Ok(apps(lin("eq_def_struct"), [ctx, xv, ed, d, refl_true(), r]))
            }
            EqCnstrProofView::DefnNat { h, x, e_prime } => {
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let ed = mk_expr_decl(m, e_prime)?;
                let d = mk_poly_decl(m, &p2)?;
                Ok(apps(
                    lin("eq_def'"),
                    [ctx, xv, ed, d, refl_true(), h.clone()],
                ))
            }
            EqCnstrProofView::Norm { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("eq_norm"), [ctx, d1, d2, refl_true(), hc]))
            }
            EqCnstrProofView::DivCoeffs { c } => {
                let k = poly_ops::gcd_coeffs(c.p(), poly_ops::get_const(c.p()));
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("eq_coeff"), [ctx, d1, d2, i(&k), refl_true(), hc]))
            }
            EqCnstrProofView::Subst { x, c1, c2: c22 } => {
                let a = poly_ops::coeff(c1.p(), x);
                let b = poly_ops::coeff(c22.p(), x);
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = eq_to_expr_proof(m, c1.clone())?;
                let h2 = eq_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("eq_eq_subst'"),
                    [ctx, i(&a), i(&b), d1, d2, d3, refl_true(), h1, h2],
                ))
            }
            EqCnstrProofView::OfLeGe { c1, c2: c22 } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let h1 = le_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(lin("eq_of_le_ge"), [ctx, d1, d2, refl_true(), h1, h2]))
            }
            EqCnstrProofView::OfZeroDvd { c } => {
                let ctx = get_context(m)?;
                let d = mk_poly_decl(m, c.p())?;
                let h = dvd_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("eq_of_zero_dvd"), [ctx, d, h]))
            }
            EqCnstrProofView::Reorder { c } => {
                let c = c.clone();
                with_prev_epoch(m, |m| eq_to_expr_proof(m, c))
            }
            EqCnstrProofView::CommRingNorm { c, e, p } => {
                let h = ring_norm(m, e, p)?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("eq_norm_poly"), [ctx, d1, d2, h, hc]))
            }
            EqCnstrProofView::DefnCommRing {
                e,
                e_prime,
                p,
                re,
                rp,
                p_prime,
            } => {
                let h = ring_norm(m, re, rp)?;
                let x = get_var_of(m, e)?;
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, &x)?;
                let ed = mk_expr_decl(m, e_prime)?;
                let d1 = mk_poly_decl(m, p)?;
                let d2 = mk_poly_decl(m, p_prime)?;
                let d3 = mk_poly_decl(m, &p2)?;
                let r = mk_eq_refl(meta(goal(m)), e.clone())?;
                Ok(apps(
                    lin("eq_def_struct_norm"),
                    [ctx, xv, ed, d1, d2, d3, refl_true(), r, h],
                ))
            }
            EqCnstrProofView::DefnNatCommRing {
                h,
                x,
                e_prime,
                p,
                re,
                rp,
                p_prime,
            } => {
                let h2 = ring_norm(m, re, rp)?;
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let ed = mk_expr_decl(m, e_prime)?;
                let d1 = mk_poly_decl(m, p)?;
                let d2 = mk_poly_decl(m, p_prime)?;
                let d3 = mk_poly_decl(m, &p2)?;
                Ok(apps(
                    lin("eq_def'_norm"),
                    [ctx, xv, ed, d1, d2, d3, refl_true(), h.clone(), h2],
                ))
            }
            EqCnstrProofView::Mul { a_q, cs } => {
                let Some(x) = first_var(&p2) else {
                    eq_throw_unexpected(goal(m), c2.clone())?;
                    return Ok(refl_true());
                };
                mk_mul_eq_proof(m, &x, a_q, cs, &c2)
            }
            EqCnstrProofView::Div { k, y_q, c } => mk_div_mod_eq_proof(m, k, y_q, c, &c2, true),
            EqCnstrProofView::Mod { k, y_q, c } => mk_div_mod_eq_proof(m, k, y_q, c, &c2, false),
            EqCnstrProofView::Pow { ka, ca_q, kb, cb_q } => {
                mk_pow_eq_proof(m, ka, ca_q, kb, cb_q, &c2)
            }
        }
    })
}

/// The split predicate's parts: `c₁`, `c₂`, `c₃?`, `left`.
fn pred_parts(s: &CooperSplit) -> (LeCnstr, LeCnstr, Option<DvdCnstr>, bool) {
    let p = s.pred();
    (
        p.c1().clone(),
        p.c2().clone(),
        p.c3_q().get().cloned(),
        p.left(),
    )
}

/// `DvdCnstr.toExprProof c'` (private).
fn dvd_to_expr_proof(m: &mut PM<'_>, c2: DvdCnstr) -> Res<Expr> {
    let key = c2.as_obj().clone();
    caching(m, &key, |m| {
        let c3 = c2.clone();
        trace(goal(m), CLS_PROOF.get(), |g| {
            crate::arith::cutsat::util::dvd_pp(g, c3)
        })?;
        let (d2, p2) = (c2.d().clone(), c2.p().clone());
        match c2.h().view() {
            DvdCnstrProofView::Core { e } => {
                let h = crate::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                slean_meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), h)
            }
            DvdCnstrProofView::CoreOfNat { e, thm, d, a } => {
                let he = crate::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                let he = slean_meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), he)?;
                let h = Expr::app(thm.clone(), he);
                let ctx = get_context(m)?;
                let ad = mk_expr_decl(m, a)?;
                let pd = mk_poly_decl(m, &p2)?;
                Ok(apps(
                    lin("dvd_norm_expr"),
                    [ctx, i(&d.to_int()), ad, pd, refl_true(), h],
                ))
            }
            DvdCnstrProofView::Norm { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hc = dvd_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("dvd_norm"),
                    [ctx, i(c.d()), d1, d3, refl_true(), hc],
                ))
            }
            DvdCnstrProofView::Elim { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hc = dvd_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("dvd_elim"),
                    [ctx, i(c.d()), d1, i(&d2), d3, refl_true(), hc],
                ))
            }
            DvdCnstrProofView::DivCoeffs { c } => {
                let g = poly_ops::gcd_coeffs(c.p(), c.d().clone());
                let g = if *c.d() < Int::from_i64(0) {
                    g.neg()
                } else {
                    g
                };
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hc = dvd_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("dvd_coeff"),
                    [ctx, i(c.d()), d1, i(&d2), d3, i(&g), refl_true(), hc],
                ))
            }
            DvdCnstrProofView::SolveCombine { c1, c2: c22 } => {
                let (dd1, a1) = dvd_get_d_a(goal(m), c1)?;
                let (dd2, a2) = dvd_get_d_a(goal(m), c22)?;
                let r = crate::arith::util::gcd_ext(&a1.mul(&dd2), &a2.mul(&dd1));
                let (g, alpha, beta) = (
                    r.fst().clone(),
                    r.snd().fst().clone(),
                    r.snd().snd().clone(),
                );
                let ctx = get_context(m)?;
                let p1d = mk_poly_decl(m, c1.p())?;
                let p2d = mk_poly_decl(m, c22.p())?;
                let p3d = mk_poly_decl(m, &p2)?;
                let rr = apps(
                    lin("dvd_solve_combine"),
                    [
                        ctx,
                        i(c1.d()),
                        p1d,
                        i(c22.d()),
                        p2d,
                        i(&d2),
                        p3d,
                        i(&g),
                        i(&alpha),
                        i(&beta),
                    ],
                );
                let h1 = dvd_to_expr_proof(m, c1.clone())?;
                let h2 = dvd_to_expr_proof(m, c22.clone())?;
                Ok(apps(rr, [refl_true(), h1, h2]))
            }
            DvdCnstrProofView::SolveElim { c1, c2: c22 } => {
                let ctx = get_context(m)?;
                let p1d = mk_poly_decl(m, c1.p())?;
                let p2d = mk_poly_decl(m, c22.p())?;
                let p3d = mk_poly_decl(m, &p2)?;
                let h1 = dvd_to_expr_proof(m, c1.clone())?;
                let h2 = dvd_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("dvd_solve_elim"),
                    [
                        ctx,
                        i(c1.d()),
                        p1d,
                        i(c22.d()),
                        p2d,
                        i(&d2),
                        p3d,
                        refl_true(),
                        h1,
                        h2,
                    ],
                ))
            }
            DvdCnstrProofView::OfEq { x, c } => {
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("dvd_of_eq"),
                    [ctx, xv, d1, i(&d2), d3, refl_true(), hc],
                ))
            }
            DvdCnstrProofView::Subst { x, c1, c2: c22 } => {
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let dd = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = eq_to_expr_proof(m, c1.clone())?;
                let h2 = dvd_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("eq_dvd_subst"),
                    [ctx, xv, d1, i(c22.d()), dd, i(&d2), d3, refl_true(), h1, h2],
                ))
            }
            DvdCnstrProofView::Cooper1 { c: s } => {
                let s = s.clone();
                let (c1, c22, c3, left) = pred_parts(&s);
                let k = s.k().clone();
                match c3 {
                    None => {
                        let thm = if left {
                            "cooper_left_split_dvd"
                        } else {
                            "cooper_right_split_dvd"
                        };
                        let ctx = get_context(m)?;
                        let d1 = mk_poly_decl(m, c1.p())?;
                        let dd2 = mk_poly_decl(m, c22.p())?;
                        let d3 = mk_poly_decl(m, &p2)?;
                        let hs = cooper_to_expr_proof(m, s)?;
                        Ok(apps(
                            lin(thm),
                            [ctx, d1, dd2, nat_to_expr(&k), i(&d2), d3, hs, refl_true()],
                        ))
                    }
                    Some(c3) => {
                        let thm = if left {
                            "cooper_dvd_left_split_dvd1"
                        } else {
                            "cooper_dvd_right_split_dvd1"
                        };
                        let ctx = get_context(m)?;
                        let d1 = mk_poly_decl(m, c1.p())?;
                        let dd2 = mk_poly_decl(m, c22.p())?;
                        let dc3 = mk_poly_decl(m, c3.p())?;
                        let d3 = mk_poly_decl(m, &p2)?;
                        let hs = cooper_to_expr_proof(m, s)?;
                        Ok(apps(
                            lin(thm),
                            [
                                ctx,
                                d1,
                                dd2,
                                dc3,
                                i(c3.d()),
                                nat_to_expr(&k),
                                i(&d2),
                                d3,
                                hs,
                                refl_true(),
                            ],
                        ))
                    }
                }
            }
            DvdCnstrProofView::Cooper2 { c: s } => {
                let s = s.clone();
                let (c1, c22, c3, left) = pred_parts(&s);
                let k = s.k().clone();
                let Some(c3) = c3 else {
                    return throw_error(
                        goal(m),
                        m!("`grind` internal error, unexpected `cooper₂` proof"),
                    );
                };
                let thm = if left {
                    "cooper_dvd_left_split_dvd2"
                } else {
                    "cooper_dvd_right_split_dvd2"
                };
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let dd2 = mk_poly_decl(m, c22.p())?;
                let dc3 = mk_poly_decl(m, c3.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hs = cooper_to_expr_proof(m, s)?;
                Ok(apps(
                    lin(thm),
                    [
                        ctx,
                        d1,
                        dd2,
                        dc3,
                        i(c3.d()),
                        nat_to_expr(&k),
                        i(&d2),
                        d3,
                        hs,
                        refl_true(),
                    ],
                ))
            }
            DvdCnstrProofView::Reorder { c } => {
                let c = c.clone();
                with_prev_epoch(m, |m| dvd_to_expr_proof(m, c))
            }
            DvdCnstrProofView::CommRingNorm { c, e, p } => {
                let h = ring_norm(m, e, p)?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hc = dvd_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("dvd_norm_poly"), [ctx, i(c.d()), d1, d3, h, hc]))
            }
        }
    })
}

/// `LeCnstr.toExprProof c'` (private).
fn le_to_expr_proof(m: &mut PM<'_>, c2: LeCnstr) -> Res<Expr> {
    let key = c2.as_obj().clone();
    caching(m, &key, |m| {
        let c3 = c2.clone();
        trace(goal(m), CLS_PROOF.get(), |g| {
            crate::arith::cutsat::util::le_pp(g, c3)
        })?;
        let p2 = c2.p().clone();
        match c2.h().view() {
            LeCnstrProofView::Core { e } => {
                let h = crate::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                slean_meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), h)
            }
            LeCnstrProofView::CoreNeg { e, p } => {
                let he = crate::goal_types::mk_eq_false_proof(goal(m), e.clone())?;
                let h = slean_meta::app_builder::exports::mk_of_eq_false(meta(goal(m)), he)?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, p)?;
                let d2 = mk_poly_decl(m, &p2)?;
                Ok(apps(lin("le_neg"), [ctx, d1, d2, refl_true(), h]))
            }
            LeCnstrProofView::CoreToInt {
                e,
                pos,
                to_int_thm,
                lhs,
                rhs,
            } => {
                let h = if pos {
                    let he = crate::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                    slean_meta::app_builder::exports::mk_of_eq_true_core_e(e.clone(), he)
                } else {
                    let he = crate::goal_types::mk_eq_false_proof(goal(m), e.clone())?;
                    slean_meta::app_builder::exports::mk_of_eq_false_core_e(e.clone(), he)
                };
                let h = Expr::app(to_int_thm.clone(), h);
                let ctx = get_context(m)?;
                let el = mk_expr_decl(m, lhs)?;
                let er = mk_expr_decl(m, rhs)?;
                let d = mk_poly_decl(m, &p2)?;
                Ok(apps(lin("le_norm_expr"), [ctx, el, er, d, refl_true(), h]))
            }
            LeCnstrProofView::OfNatNonneg { a } => Ok(Expr::app(
                Expr::r#const(TO_NAT_NONNEG.get().clone(), List::nil()),
                a.clone(),
            )),
            LeCnstrProofView::Bound { h } => Ok(h.clone()),
            LeCnstrProofView::Dec { h } => Ok(Expr::fvar(h.clone())),
            LeCnstrProofView::Norm { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = le_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("le_norm"), [ctx, d1, d2, refl_true(), hc]))
            }
            LeCnstrProofView::DivCoeffs { c } => {
                let k = gcd_coeffs_prime(c.p());
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = le_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("le_coeff"),
                    [ctx, d1, d2, i(&k.to_int()), refl_true(), hc],
                ))
            }
            LeCnstrProofView::Combine { c1, c2: c22 } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = le_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("le_combine"),
                    [ctx, d1, d2, d3, refl_true(), h1, h2],
                ))
            }
            LeCnstrProofView::CombineDivCoeffs { c1, c2: c22, k } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = le_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("le_combine_coeff"),
                    [ctx, d1, d2, d3, i(k), refl_true(), h1, h2],
                ))
            }
            LeCnstrProofView::Subst { x, c1, c2: c22 } => {
                let a = poly_ops::coeff(c1.p(), x);
                let thm = if a >= Int::from_i64(0) {
                    "eq_le_subst_nonneg"
                } else {
                    "eq_le_subst_nonpos"
                };
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = eq_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(lin(thm), [ctx, xv, d1, d2, d3, refl_true(), h1, h2]))
            }
            LeCnstrProofView::OfLeDiseq { c1, c2: c22 } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = le_to_expr_proof(m, c1.clone())?;
                let h2 = diseq_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("le_of_le_diseq"),
                    [ctx, d1, d2, d3, refl_true(), h1, h2],
                ))
            }
            LeCnstrProofView::DvdTight { c1, c2: c22 }
            | LeCnstrProofView::NegDvdTight { c1, c2: c22 } => {
                let thm = if matches!(c2.h().view(), LeCnstrProofView::DvdTight { .. }) {
                    "dvd_le_tight"
                } else {
                    "dvd_neg_le_tight"
                };
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = dvd_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin(thm),
                    [ctx, i(c1.d()), d1, d2, d3, refl_true(), h1, h2],
                ))
            }
            LeCnstrProofView::OfDiseqSplit { c1, dec_var, h, .. } => {
                let q2 = poly_ops::add_const(c1.p().clone(), &Int::from_i64(1));
                let h_false = unsat_to_expr_proof_core(m, h.clone())?;
                let lhs = denote_expr_using_curr_vars(m, &q2)?;
                let ty = slean_data::vocab::expr3::mk_int_le(
                    lhs,
                    slean_data::vocab::expr3::mk_int_lit(&Int::from_i64(0)),
                );
                let body = slean_leanobj::abstract_::abstract_(
                    &h_false,
                    &LArray::from_vec(vec![Expr::fvar(dec_var.clone())]),
                );
                let h_not = Expr::lam(H.get().clone(), ty, body, BinderInfo::Default);
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, &q2)?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = diseq_to_expr_proof(m, c1.clone())?;
                Ok(apps(
                    lin("diseq_split_resolve"),
                    [ctx, d1, d2, d3, refl_true(), h1, h_not],
                ))
            }
            LeCnstrProofView::Cooper { c: s } => {
                let s = s.clone();
                let (c1, c22, c3, left) = pred_parts(&s);
                let k = s.k().clone();
                let coeff = if left {
                    poly_ops::lead_coeff(c22.p())
                } else {
                    poly_ops::lead_coeff(c1.p())
                };
                match c3 {
                    None => {
                        let thm = if left {
                            "cooper_left_split_ineq"
                        } else {
                            "cooper_right_split_ineq"
                        };
                        let ctx = get_context(m)?;
                        let d1 = mk_poly_decl(m, c1.p())?;
                        let d2 = mk_poly_decl(m, c22.p())?;
                        let d3 = mk_poly_decl(m, &p2)?;
                        let hs = cooper_to_expr_proof(m, s)?;
                        Ok(apps(
                            lin(thm),
                            [ctx, d1, d2, nat_to_expr(&k), i(&coeff), d3, hs, refl_true()],
                        ))
                    }
                    Some(c3) => {
                        let thm = if left {
                            "cooper_dvd_left_split_ineq"
                        } else {
                            "cooper_dvd_right_split_ineq"
                        };
                        let ctx = get_context(m)?;
                        let d1 = mk_poly_decl(m, c1.p())?;
                        let d2 = mk_poly_decl(m, c22.p())?;
                        let dc3 = mk_poly_decl(m, c3.p())?;
                        let d3 = mk_poly_decl(m, &p2)?;
                        let hs = cooper_to_expr_proof(m, s)?;
                        Ok(apps(
                            lin(thm),
                            [
                                ctx,
                                d1,
                                d2,
                                dc3,
                                i(c3.d()),
                                nat_to_expr(&k),
                                i(&coeff),
                                d3,
                                hs,
                                refl_true(),
                            ],
                        ))
                    }
                }
            }
            LeCnstrProofView::Reorder { c } => {
                let c = c.clone();
                with_prev_epoch(m, |m| le_to_expr_proof(m, c))
            }
            LeCnstrProofView::CommRingNorm { c, e, p } => {
                let h = ring_norm(m, e, p)?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = le_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("le_norm_poly"), [ctx, d1, d2, h, hc]))
            }
        }
    })
}

/// `DiseqCnstr.toExprProof c'` (private).
fn diseq_to_expr_proof(m: &mut PM<'_>, c2: DiseqCnstr) -> Res<Expr> {
    let key = c2.as_obj().clone();
    caching(m, &key, |m| {
        let p2 = c2.p().clone();
        match c2.h().view() {
            DiseqCnstrProofView::Core0 { a, zero } => {
                crate::diseq::mk_diseq_proof(goal(m), a.clone(), zero.clone())
            }
            DiseqCnstrProofView::Core { a, b, p1, p2: q2 } => {
                let h = crate::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, p1)?;
                let d2 = mk_poly_decl(m, q2)?;
                let d3 = mk_poly_decl(m, &p2)?;
                Ok(apps(
                    lin("diseq_of_core"),
                    [ctx, d1, d2, d3, refl_true(), h],
                ))
            }
            DiseqCnstrProofView::CoreToInt {
                a,
                b,
                to_int_thm,
                lhs,
                rhs,
            } => {
                let he = crate::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
                let h = Expr::app(to_int_thm.clone(), he);
                let ctx = get_context(m)?;
                let el = mk_expr_decl(m, lhs)?;
                let er = mk_expr_decl(m, rhs)?;
                let d = mk_poly_decl(m, &p2)?;
                Ok(apps(
                    lin("not_eq_norm_expr"),
                    [ctx, el, er, d, refl_true(), h],
                ))
            }
            DiseqCnstrProofView::Norm { c } | DiseqCnstrProofView::Neg { c } => {
                let thm = if matches!(c2.h().view(), DiseqCnstrProofView::Norm { .. }) {
                    "diseq_norm"
                } else {
                    "diseq_neg"
                };
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = diseq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin(thm), [ctx, d1, d2, refl_true(), hc]))
            }
            DiseqCnstrProofView::DivCoeffs { c } => {
                let k = poly_ops::gcd_coeffs(c.p(), poly_ops::get_const(c.p()));
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = diseq_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("diseq_coeff"),
                    [ctx, d1, d2, i(&k), refl_true(), hc],
                ))
            }
            DiseqCnstrProofView::Subst { x, c1, c2: c22 } => {
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = eq_to_expr_proof(m, c1.clone())?;
                let h2 = diseq_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("eq_diseq_subst"),
                    [ctx, xv, d1, d2, d3, refl_true(), h1, h2],
                ))
            }
            DiseqCnstrProofView::Reorder { c } => {
                let c = c.clone();
                with_prev_epoch(m, |m| diseq_to_expr_proof(m, c))
            }
            DiseqCnstrProofView::CommRingNorm { c, e, p } => {
                let h = ring_norm(m, e, p)?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = diseq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("diseq_norm_poly"), [ctx, d1, d2, h, hc]))
            }
        }
    })
}

/// `CooperSplit.toExprProof s` (private).
fn cooper_to_expr_proof(m: &mut PM<'_>, s: CooperSplit) -> Res<Expr> {
    let key = s.as_obj().clone();
    caching(m, &key, |m| match s.h().view() {
        CooperSplitProofView::Dec { h } => Ok(Expr::fvar(h.clone())),
        CooperSplitProofView::Last { hs, .. } => {
            let hs = hs.clone();
            let (c1, c22, c3, left) = pred_parts(&s);
            let n = crate::arith::cutsat::util::cooper_num_cases(s.pred());
            if Nat::small(hs.len() + 1) != n {
                let pp1 = crate::arith::cutsat::util::le_pp(goal(m), c1.clone())?;
                let pp2 = crate::arith::cutsat::util::le_pp(goal(m), c22.clone())?;
                let pp3 = match &c3 {
                    Some(c3) => crate::arith::cutsat::util::dvd_pp(goal(m), c3.clone())?,
                    None => m!(""),
                };
                return throw_error(
                    goal(m),
                    m!(
                        "`grind` internal error, unexpected number of cases at `CooperSplit` hs.size: ",
                        slean_core::rt::message::of_text(&hs.len().to_string()),
                        ", n: ",
                        slean_core::rt::message::of_text(&n.to_string()),
                        ", left: ",
                        slean_core::rt::message::of_text(if left { "true" } else { "false" }),
                        "\nc₁: ",
                        pp1,
                        "\nc₂: ",
                        pp2,
                        "\nc₃: ",
                        pp3
                    ),
                );
            }
            let (base, pred) = match &c3 {
                None => {
                    let (thm, pn) = if left {
                        ("cooper_left", "cooper_left_split")
                    } else {
                        ("cooper_right", "cooper_right_split")
                    };
                    let ctx = get_context(m)?;
                    let d1 = mk_poly_decl(m, c1.p())?;
                    let d2 = mk_poly_decl(m, c22.p())?;
                    let h1 = le_to_expr_proof(m, c1.clone())?;
                    let h2 = le_to_expr_proof(m, c22.clone())?;
                    let base = apps(
                        lin(thm),
                        [ctx, d1, d2, nat_to_expr(&n), refl_true(), h1, h2],
                    );
                    let ctx = get_context(m)?;
                    let d1 = mk_poly_decl(m, c1.p())?;
                    let d2 = mk_poly_decl(m, c22.p())?;
                    (base, apps(lin(pn), [ctx, d1, d2]))
                }
                Some(c3) => {
                    let (thm, pn) = if left {
                        ("cooper_dvd_left", "cooper_dvd_left_split")
                    } else {
                        ("cooper_dvd_right", "cooper_dvd_right_split")
                    };
                    let ctx = get_context(m)?;
                    let d1 = mk_poly_decl(m, c1.p())?;
                    let d2 = mk_poly_decl(m, c22.p())?;
                    let d3 = mk_poly_decl(m, c3.p())?;
                    let h1 = le_to_expr_proof(m, c1.clone())?;
                    let h2 = le_to_expr_proof(m, c22.clone())?;
                    let h3 = dvd_to_expr_proof(m, c3.clone())?;
                    let base = apps(
                        lin(thm),
                        [
                            ctx,
                            d1,
                            d2,
                            d3,
                            i(c3.d()),
                            nat_to_expr(&n),
                            refl_true(),
                            h1,
                            h2,
                            h3,
                        ],
                    );
                    let ctx = get_context(m)?;
                    let d1 = mk_poly_decl(m, c1.p())?;
                    let d2 = mk_poly_decl(m, c22.p())?;
                    let d3 = mk_poly_decl(m, c3.p())?;
                    (base, apps(lin(pn), [ctx, d1, d2, d3, i(c3.d())]))
                }
            };
            let mut k = n.clone();
            let mut result = apps(
                lin("orOver_cases"),
                [nat_to_expr(&n.sub(&Nat::small(1))), pred.clone(), base],
            );
            for p in hs.iter() {
                let (fvar_id, c) = (p.fst().clone(), p.snd().clone());
                let ty = Expr::app(pred.clone(), nat_to_expr(&k.sub(&Nat::small(1))));
                let h = unsat_to_expr_proof_core(m, c)?;
                let body = slean_leanobj::abstract_::abstract_(
                    &h,
                    &LArray::from_vec(vec![Expr::fvar(fvar_id)]),
                );
                let h_not = Expr::lam(H.get().clone(), ty, body, BinderInfo::Default);
                result = Expr::app(result, h_not);
                k = k.sub(&Nat::small(1));
            }
            Ok(result)
        }
    })
}

/// `UnsatProof.toExprProofCore h` (private): the proof of `False`.
fn unsat_to_expr_proof_core(m: &mut PM<'_>, h: UnsatProof) -> Res<Expr> {
    match h.view() {
        UnsatProofView::Le { c } => {
            let ctx = get_context(m)?;
            let d = mk_poly_decl(m, c.p())?;
            let hc = le_to_expr_proof(m, c.clone())?;
            Ok(apps(lin("le_unsat"), [ctx, d, refl_true(), hc]))
        }
        UnsatProofView::Dvd { c } => {
            let ctx = get_context(m)?;
            let d = mk_poly_decl(m, c.p())?;
            let hc = dvd_to_expr_proof(m, c.clone())?;
            Ok(apps(lin("dvd_unsat"), [ctx, i(c.d()), d, refl_true(), hc]))
        }
        UnsatProofView::Eq { c } => {
            if poly_ops::is_unsat_eq(c.p()) {
                let ctx = get_context(m)?;
                let d = mk_poly_decl(m, c.p())?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("eq_unsat"), [ctx, d, refl_true(), hc]))
            } else {
                let k = gcd_coeffs_prime(c.p());
                let ctx = get_context(m)?;
                let d = mk_poly_decl(m, c.p())?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("eq_unsat_coeff"),
                    [ctx, d, i(&k.to_int()), refl_true(), hc],
                ))
            }
        }
        UnsatProofView::Diseq { c } => {
            let ctx = get_context(m)?;
            let d = mk_poly_decl(m, c.p())?;
            let hc = diseq_to_expr_proof(m, c.clone())?;
            Ok(apps(lin("diseq_unsat"), [ctx, d, refl_true(), hc]))
        }
        UnsatProofView::Cooper { c1, c2, c3 } => {
            let PolyView::Add { k: cc, .. } = c3.p().view() else {
                dvd_throw_unexpected(goal(m), c3.clone())?;
                return Ok(refl_true());
            };
            let d = c3.d().clone();
            let r = crate::arith::util::gcd_ext(cc, &d);
            let (alpha, beta) = (r.snd().fst().clone(), r.snd().snd().clone());
            let ctx = get_context(m)?;
            let d1 = mk_poly_decl(m, c1.p())?;
            let d2 = mk_poly_decl(m, c2.p())?;
            let d3 = mk_poly_decl(m, c3.p())?;
            let hh = apps(
                lin("cooper_unsat"),
                [ctx, d1, d2, d3, i(c3.d()), i(&alpha), i(&beta)],
            );
            let h1 = le_to_expr_proof(m, c1.clone())?;
            let h2 = le_to_expr_proof(m, c2.clone())?;
            let h3 = dvd_to_expr_proof(m, c3.clone())?;
            Ok(apps(hh, [refl_true(), h1, h2, h3]))
        }
    }
}

/// Exports of the private `toExprProof` functions.
pub fn entry_dvd_to_expr_proof(m: &mut PM<'_>, c: DvdCnstr) -> Res<Expr> {
    dvd_to_expr_proof(m, c)
}
pub fn entry_le_to_expr_proof(m: &mut PM<'_>, c: LeCnstr) -> Res<Expr> {
    le_to_expr_proof(m, c)
}
pub fn entry_diseq_to_expr_proof(m: &mut PM<'_>, c: DiseqCnstr) -> Res<Expr> {
    diseq_to_expr_proof(m, c)
}
pub fn entry_cooper_to_expr_proof(m: &mut PM<'_>, s: CooperSplit) -> Res<Expr> {
    cooper_to_expr_proof(m, s)
}
pub fn entry_unsat_to_expr_proof_core(m: &mut PM<'_>, h: UnsatProof) -> Res<Expr> {
    unsat_to_expr_proof_core(m, h)
}

/// `m ^ n` for `m : Int`, `n : Nat` (`Int.pow`), by repeated squaring.
fn int_pow(m: &Int, n: &Nat) -> Int {
    let mut e = n.to_u64().unwrap_or(u64::MAX);
    let mut base = m.clone();
    let mut r = Int::from_i64(1);
    while e > 0 {
        if e & 1 == 1 {
            r = r.mul(&base);
        }
        e >>= 1;
        if e > 0 {
            base = base.mul(&base);
        }
    }
    r
}

// ---------------------------------------------------------------------------------------------
// The decision-variable collection (`collectDecVars`): the cutsat decisions a proof depends on,
// each constraint visited once (by address).
// ---------------------------------------------------------------------------------------------

mod dec_vars {
    use lean_types::ProdApi;
    use lean_types::lean::expr::FVarId;
    use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
        CooperSplit, CooperSplitApi, CooperSplitPredApi, CooperSplitProofView, DiseqCnstr,
        DiseqCnstrApi, DiseqCnstrProofView, DvdCnstr, DvdCnstrApi, DvdCnstrProofView, EqCnstr,
        EqCnstrApi, EqCnstrProofView, LeCnstr, LeCnstrApi, LeCnstrProofView, UnsatProof,
        UnsatProofView,
    };
    use lean_types::prelude::*;

    pub struct St {
        visited: std::collections::HashSet<usize>,
        pub found: Vec<FVarId>,
    }

    pub(crate) use crate::arith::linear::proof::DecVarsSink as Sink;

    impl Sink for St {
        fn already_visited(&mut self, o: &lean_obj::Obj) -> bool {
            !self.visited.insert(o.addr())
        }
        fn mark_as_found(&mut self, h: &FVarId) {
            self.found.push(h.clone())
        }
    }

    pub fn eq<S: Sink>(c: &EqCnstr, st: &mut S) {
        if st.already_visited(c.obj()) {
            return;
        }
        use EqCnstrProofView as V;
        match c.h().view() {
            V::CommRingNorm { c, .. }
            | V::Reorder { c }
            | V::Norm { c }
            | V::DivCoeffs { c }
            | V::Div { c, .. }
            | V::Mod { c, .. } => eq(c, st),
            V::OfZeroDvd { c } => dvd(c, st),
            V::Subst { c1, c2, .. } => {
                eq(c1, st);
                eq(c2, st);
            }
            V::OfLeGe { c1, c2 } => {
                le(c1, st);
                le(c2, st);
            }
            V::Mul { cs, .. } => {
                for p in cs.iter() {
                    eq(p.snd().snd(), st);
                }
            }
            V::Pow { ca_q, cb_q, .. } => {
                if let Some(c) = ca_q.get() {
                    eq(c, st);
                }
                if let Some(c) = cb_q.get() {
                    eq(c, st);
                }
            }
            _ => {}
        }
    }

    pub fn cooper<S: Sink>(s: &CooperSplit, st: &mut S) {
        if st.already_visited(s.obj()) {
            return;
        }
        let pred = s.pred();
        le(pred.c1(), st);
        le(pred.c2(), st);
        if let Some(c3) = pred.c3_q().get() {
            dvd(c3, st);
        }
        match s.h().view() {
            CooperSplitProofView::Dec { h } => st.mark_as_found(h),
            CooperSplitProofView::Last { dec_vars, .. } => {
                dec_vars.iter().for_each(|h| st.mark_as_found(h))
            }
        }
    }

    pub fn dvd<S: Sink>(c: &DvdCnstr, st: &mut S) {
        if st.already_visited(c.obj()) {
            return;
        }
        use DvdCnstrProofView as V;
        match c.h().view() {
            V::Cooper1 { c } | V::Cooper2 { c } => cooper(c, st),
            V::CommRingNorm { c, .. }
            | V::Reorder { c }
            | V::Norm { c }
            | V::Elim { c }
            | V::DivCoeffs { c } => dvd(c, st),
            V::OfEq { c, .. } => eq(c, st),
            V::SolveCombine { c1, c2 } | V::SolveElim { c1, c2 } => {
                dvd(c1, st);
                dvd(c2, st);
            }
            V::Subst { c1, c2, .. } => {
                eq(c1, st);
                dvd(c2, st);
            }
            _ => {}
        }
    }

    pub fn le<S: Sink>(c: &LeCnstr, st: &mut S) {
        if st.already_visited(c.obj()) {
            return;
        }
        use LeCnstrProofView as V;
        match c.h().view() {
            V::Dec { h } => st.mark_as_found(h),
            V::CommRingNorm { c, .. } | V::Reorder { c } | V::Norm { c } | V::DivCoeffs { c } => {
                le(c, st)
            }
            V::Cooper { c } => cooper(c, st),
            V::DvdTight { c1, c2 } | V::NegDvdTight { c1, c2 } => {
                dvd(c1, st);
                le(c2, st);
            }
            V::Combine { c1, c2 } | V::CombineDivCoeffs { c1, c2, .. } => {
                le(c1, st);
                le(c2, st);
            }
            V::Subst { c1, c2, .. } => {
                eq(c1, st);
                le(c2, st);
            }
            V::OfLeDiseq { c1, c2 } => {
                le(c1, st);
                diseq(c2, st);
            }
            V::OfDiseqSplit { dec_vars, .. } => dec_vars.iter().for_each(|h| st.mark_as_found(h)),
            _ => {}
        }
    }

    pub fn diseq<S: Sink>(c: &DiseqCnstr, st: &mut S) {
        if st.already_visited(c.obj()) {
            return;
        }
        use DiseqCnstrProofView as V;
        match c.h().view() {
            V::CommRingNorm { c, .. }
            | V::Reorder { c }
            | V::Norm { c }
            | V::DivCoeffs { c }
            | V::Neg { c } => diseq(c, st),
            V::Subst { c1, c2, .. } => {
                eq(c1, st);
                diseq(c2, st);
            }
            _ => {}
        }
    }

    /// `UnsatProof.collectDecVars h`.
    pub fn unsat_into<S: Sink>(h: &UnsatProof, st: &mut S) {
        match h.view() {
            UnsatProofView::Le { c } => le(c, st),
            UnsatProofView::Dvd { c } => dvd(c, st),
            UnsatProofView::Eq { c } => eq(c, st),
            UnsatProofView::Diseq { c } => diseq(c, st),
            UnsatProofView::Cooper { c1, c2, c3 } => {
                le(c1, st);
                le(c2, st);
                dvd(c3, st);
            }
        }
    }

    /// `UnsatProof.collectDecVars h`, run from an empty state.
    pub fn unsat(h: &UnsatProof) -> Vec<FVarId> {
        let mut st = St {
            visited: std::collections::HashSet::new(),
            found: Vec::new(),
        };
        unsat_into(h, &mut st);
        st.found
    }
}

/// `CollectDecVarsM.run (h.collectDecVars) decVars`: the decision variables `h` depends on (the
/// collection's `found` set, possibly with repeats, which the caller's set drops).
pub fn unsat_proof_collect_dec_vars(h: &UnsatProof) -> Vec<lean_types::lean::expr::FVarId> {
    dec_vars::unsat(h)
}

// ---------------------------------------------------------------------------------------------
// The proof context: the declarations of every epoch bound as `let`s (`withProofContext`,
// `mkContext`, `mkRingContext`), then `UnsatProof.toExprProof` and `setInconsistent`.
// ---------------------------------------------------------------------------------------------

name! {
    C_INT = "Int",
    C_RARRAY = "Lean.RArray",
    C_INT_LIN_EXPR = "Int.Internal.Linear.Expr",
    C_INT_LIN_POLY = "Int.Internal.Linear.Poly",
    C_CR_EXPR = "Lean.Grind.CommRing.Expr",
    C_CR_POLY = "Lean.Grind.CommRing.Poly",
    N_CTX_E = "e",
    N_CTX_P = "p",
    N_CTX_CTX = "ctx",
    N_CTX_RE = "re",
    N_CTX_RP = "rp",
    N_CTX_RCTX = "rctx",
}

fn cnst0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn rarray_int() -> Expr {
    Expr::app(
        Expr::r#const(
            C_RARRAY.get().clone(),
            List::from_vec(vec![lean_types::lean::level::Level::zero()]),
        ),
        cnst0(C_INT.get()),
    )
}

fn proof_st(m: &mut PM<'_>) -> lean_types::lean::meta::tactic::grind::arith::cutsat::proof::State {
    m.inner().with_state(|s| s.clone())
}

/// `mkContext ctxVar epoch? vars decls h` (private): one epoch's declarations bound over `h`
/// (suffixed with the epoch when it is superseded), its variables renamed densely, and the
/// variable context bound when used.
fn mk_context(
    m: &mut PM<'_>,
    ctx_var: &Expr,
    epoch: Option<usize>,
    vars: &Vars,
    decls: &EpochDecls,
    h: Expr,
) -> Res<Expr> {
    use crate::arith::cutsat::var_rename as vr;
    use crate::arith::linear::proof::{collect_map_vars, mk_let_of_map, nat_e, vars_at};
    use crate::var_rename::FoundVars;
    use crate::var_rename::{collect_var, found_vars_to_array, mk_var_rename};
    use lean_containers::HashSetExt;
    use lean_types::init::data::int::linear::Expr as LinExpr;
    slean_version::if_ge_4_36! {
        use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::EpochDeclsApi;
    }
    let mk_name = |n: &Name| -> Name {
        match epoch {
            None => n.clone(),
            Some(i) => slean_init::core_data::init::meta::defs::name_append_index_after(n.clone(), Nat::small(i)),
        }
    };
    let var_decls = decls.var_decls().obj().clone();
    let poly_decls = decls.poly_decls().obj().clone();
    let expr_decls = decls.expr_decls().obj().clone();
    let used = collect_map_vars(&var_decls, FoundVars::empty(), |k, s| {
        collect_var(Nat::cast_ref(k).clone(), s)
    });
    let used = collect_map_vars(&poly_decls, used, |k, s| {
        vr::poly_collect_vars(Poly::cast_ref(k).clone(), s)
    });
    let used = collect_map_vars(&expr_decls, used, |k, s| {
        vr::expr_collect_vars(LinExpr::cast_ref(k).clone(), s)
    });
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let vars = vars_at(vars, &vars2)?;
    let vd = HashMap::<Nat, Expr>::cast_ref(&var_decls);
    let default = slean_data::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone();
    let var_fvars: LArray<Expr> = vars2
        .iter()
        .map(|x| vd.get(x).cloned().unwrap_or_else(|| default.clone()))
        .collect();
    let var_ids: LArray<Expr> = (0..vars2.len()).map(|i| nat_e(&Nat::small(i))).collect();
    let h = slean_data::vocab::expr2::replace_fvars(&h, &var_fvars, &var_ids);
    let r = var_rename.clone();
    let h = mk_let_of_map(
        &expr_decls,
        h,
        &mk_name(N_CTX_E.get()),
        &cnst0(C_INT_LIN_EXPR.get()),
        |e| {
            slean_simp::arith::exports::int_of_linear_expr(vr::expr_rename_vars(
                LinExpr::cast_ref(e).clone(),
                &r,
            ))
        },
    );
    let h = mk_let_of_map(
        &poly_decls,
        h,
        &mk_name(N_CTX_P.get()),
        &cnst0(C_INT_LIN_POLY.get()),
        |p| {
            slean_simp::arith::exports::int_of_poly(vr::poly_rename_vars(
                Poly::cast_ref(p).clone(),
                &r,
            ))
        },
    );
    let h = slean_leanobj::abstract_::abstract_(&h, &LArray::from_vec(vec![ctx_var.clone()]));
    if h.loose_bvar_range() > 0 {
        let ctx_val = to_context_expr_core(meta(goal(m)), &vars, &cnst0(C_INT.get()))?;
        Ok(Expr::let_e(
            mk_name(N_CTX_CTX.get()),
            rarray_int(),
            ctx_val,
            h,
            false,
        ))
    } else {
        Ok(h)
    }
}

/// `mkRingContext h` (private): the `CommRing` declarations bound over `h` when cutsat used the
/// `Int` ring, with that ring's variable context.
fn mk_ring_context(m: &mut PM<'_>, h: Expr) -> Res<Expr> {
    use crate::arith::linear::proof::{collect_map_vars, mk_let_of_map, vars_at};
    use crate::var_rename::FoundVars;
    use crate::var_rename::{found_vars_to_array, mk_var_rename};
    use lean_containers::HashSetExt;
    use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly as RingPoly};
    use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{ContextApi, StateApi};
    use slean_sym::arith::var_rename as svr;
    if !get(goal(m))?.used_comm_ring() {
        return Ok(h);
    }
    let Some(ring_id) = get_int_ring_id_q(goal(m))?.get().cloned() else {
        return Ok(h);
    };
    let rctx = lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context::mk(
        ring_id, false,
    );
    let all = {
        use lean_obj::monad::MonadHandle;
        let mut rm = lean_obj::monad::ReaderLayer::new(&rctx, goal(m).reborrow());
        let st = crate::arith::comm_ring::ring_m::get_comm_ring_state(&mut rm)?;
        PersistentArray::<Expr>::cast_ref(crate::arith::comm_ring::types::comm_ring_state_vars(&st))
            .clone()
    };
    let st = proof_st(m);
    let ring_poly_decls = st.ring_poly_decls().obj().clone();
    let ring_expr_decls = st.ring_expr_decls().obj().clone();
    let used = collect_map_vars(&ring_poly_decls, FoundVars::empty(), |k, s| {
        svr::poly_collect_vars(RingPoly::cast_ref(k), s)
    });
    let used = collect_map_vars(&ring_expr_decls, used, |k, s| {
        svr::expr_collect_vars(RingExpr::cast_ref(k), s)
    });
    let vars2 = found_vars_to_array(&used);
    let var_rename = mk_var_rename(&vars2);
    let vars = vars_at(&all, &vars2)?;
    let r = var_rename.clone();
    let h = mk_let_of_map(
        &ring_expr_decls,
        h,
        N_CTX_RE.get(),
        &cnst0(C_CR_EXPR.get()),
        |e| {
            slean_sym::arith::to_expr::of_ring_expr(svr::expr_rename_vars(
                RingExpr::cast_ref(e),
                &r,
            ))
        },
    );
    let h = mk_let_of_map(
        &ring_poly_decls,
        h,
        N_CTX_RP.get(),
        &cnst0(C_CR_POLY.get()),
        |p| slean_sym::arith::to_expr::of_poly(svr::poly_rename_vars(RingPoly::cast_ref(p), &r)),
    );
    let rc = m.ctx().ring_ctx().clone();
    let h = slean_leanobj::abstract_::abstract_(&h, &LArray::from_vec(vec![rc]));
    if h.loose_bvar_range() > 0 {
        let ctx_val = to_context_expr_core(meta(goal(m)), &vars, &cnst0(C_INT.get()))?;
        Ok(Expr::let_e(
            N_CTX_RCTX.get().clone(),
            rarray_int(),
            ctx_val,
            h,
            false,
        ))
    } else {
        Ok(h)
    }
}

/// `withProofContext x` (private): `x` in a fresh `ProofM` (one variable context per epoch, the
/// current epoch last), its declarations then bound by `mkRingContext` and each epoch's
/// `mkContext`.
pub fn with_proof_context(
    g: &mut GoalM<'_>,
    x: impl FnOnce(&mut PM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    use lean_obj::monad::{MonadHandle, ReaderLayer, StateLayer};
    use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{
        Context as PCtx, ContextApi, State as PState, StateApi,
    };
    let e8 = || lean_containers::hash_map::raw::empty(8);
    slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::EpochDeclsApi;
            let num_epochs = PersistentArrayExt::size(
                PersistentArray::<Prod<Vars, VarMap>>::cast_ref(get(g)?.vars_history()),
            ) + 1;
            let mut ctxs = Vec::with_capacity(num_epochs);
            for _ in 0..num_epochs {
                ctxs.push(Expr::fvar(slean_meta::basic::MetaOps::mk_fresh_fvar_id(
                    meta(g),
                )));
            }
            let ring_ctx = Expr::fvar(slean_meta::basic::MetaOps::mk_fresh_fvar_id(meta(g)));
            let pctx = PCtx::mk(LArray::from_vec(ctxs), Nat::small(num_epochs - 1), ring_ctx);
            let empty_decls = || {
                EpochDecls::mk(
                    HashMap::from_obj(e8()),
                    HashMap::from_obj(e8()),
                    HashMap::from_obj(e8()),
                )
            };
            let init = PState::mk(
                HashMap::from_obj(e8()),
                LArray::from_vec((0..num_epochs).map(|_| empty_decls()).collect()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
            );
            let (r, _) = StateLayer::run(init, g.reborrow(), |sl| {
                let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
                let m = &mut pm;
                let mut h = x(m)?;
                h = mk_ring_context(m, h)?;
                let ctxs = m.ctx().ctxs().clone();
                let history = PersistentArray::<Prod<Vars, VarMap>>::cast_ref(
                    get(goal(m))?.vars_history(),
                )
                .clone();
                let n = PersistentArrayExt::size(&history);
                for i in 0..n {
                    let Some(c) = ctxs.get(i).cloned() else {
                        return panic_m(
                            "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                        );
                    };
                    let vars = at(&history, i).fst().clone();
                    let Some(ds) = proof_st(m).decls().get(i).cloned() else {
                        return panic_m(
                            "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                        );
                    };
                    h = mk_context(m, &c, Some(i), &vars, &ds, h)?;
                }
                let back = ctxs
                    .get(ctxs.len().wrapping_sub(1))
                    .cloned()
                    .unwrap_or_else(|| {
                        slean_data::lean_globals::lean::expr::INST_INHABITED_EXPR
                            .get()
                            .default()
                            .clone()
                    });
                let vars = Vars::cast_ref(get(goal(m))?.vars()).clone();
                let ds = proof_st(m)
                    .decls()
                    .iter()
                    .last()
                    .cloned()
                    .unwrap_or_else(empty_decls);
                mk_context(m, &back, None, &vars, &ds, h)
            });
            r
        }
    } else {
        {
            let ctx = Expr::fvar(slean_meta::basic::MetaOps::mk_fresh_fvar_id(meta(g)));
            let ctx_prime = Expr::fvar(slean_meta::basic::MetaOps::mk_fresh_fvar_id(meta(g)));
            let ring_ctx = Expr::fvar(slean_meta::basic::MetaOps::mk_fresh_fvar_id(meta(g)));
            let pctx = PCtx::mk(ctx.clone(), ctx_prime.clone(), ring_ctx, false);
            let init = PState::mk(
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
                HashMap::from_obj(e8()),
            );
            let (r, _) = StateLayer::run(init, g.reborrow(), |sl| {
                let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
                let m = &mut pm;
                let mut h = x(m)?;
                h = mk_ring_context(m, h)?;
                let vars = Vars::cast_ref(get(goal(m))?.vars()).clone();
                let vars_prime = Vars::cast_ref(get(goal(m))?.vars_prime()).clone();
                let st = proof_st(m);
                let ds_prime = EpochDecls::mk(
                    st.var_decls_prime().clone(),
                    st.poly_decls_prime().clone(),
                    st.expr_decls_prime().clone(),
                );
                h = mk_context(m, &ctx_prime, Some(0), &vars_prime, &ds_prime, h)?;
                let st = proof_st(m);
                let ds = EpochDecls::mk(
                    st.var_decls().clone(),
                    st.poly_decls().clone(),
                    st.expr_decls().clone(),
                );
                mk_context(m, &ctx, None, &vars, &ds, h)
            });
            r
        }
    })
}

/// `UnsatProof.toExprProof h`: the proof of `False` for the unsatisfiability witness `h`.
pub fn unsat_proof_to_expr_proof_safe(g: &mut GoalM<'_>, h: UnsatProof) -> Res<Expr> {
    slean_version::if_4_35! { if true { return held_4_35_unsat_proof_to_expr_proof_safe(g, h); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    with_proof_context(g, |pm| unsat_to_expr_proof_core(pm, h))
}

/// `setInconsistent h`: the conflict recorded while case splits are active, else the goal closed.
pub fn set_inconsistent_safe(g: &mut GoalM<'_>, h: UnsatProof) -> Res<()> {
    if get(g)?.case_splits() {
        super::util::modify(g, move |s| s.with_conflict_q(LOption::some(h)));
        Ok(())
    } else {
        let p = unsat_proof_to_expr_proof_safe(g, h)?;
        crate::types_misc::close_goal(g, p)
    }
}

/// `toContextExprCore vars type` (private): the variables' `RArray` over `type` (`0` when there
/// are none).
pub fn to_context_expr_core(
    m: &mut lean_types::monad::MetaM<'_>,
    vars: &LArray<Expr>,
    ty: &Expr,
) -> Res<Expr> {
    let v: Vec<Expr> = vars.iter().cloned().collect();
    let zero = slean_data::vocab::expr3::mk_int_lit(&lean_obj::Int::from_i64(0));
    slean_sym::arith::to_expr::mk_context(m, ty, &zero, &v)
}

/// `toContextExprCore`'s C entry signature.
pub fn entry_to_context_expr_core(
    m: &mut lean_types::monad::MetaM<'_>,
    vars: LArray<Expr>,
    ty: Expr,
) -> Res<Expr> {
    let ty = &ty;
    let vars = &vars;
    to_context_expr_core(m, vars, ty)
}

/// `getIntRingId?` (`Cutsat/CommRing.lean`): the commutative-ring id of `Int`.
pub fn get_int_ring_id_q(g: &mut GoalM<'_>) -> Res<LOption<Nat>> {
    let int = slean_sym::sym_m::get_int_expr(crate::handles::sym(g))?;
    crate::arith::comm_ring::ring_id::get_comm_ring_id(g, int)
}

type DecVarSet =
    lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>;
type CollectState = lean_types::lean::meta::tactic::grind::arith::util::State;

fn collect_entry(
    s: CollectState,
    f: impl FnOnce(&mut crate::arith::linear::proof::LeanDecVars),
) -> lean_obj::Obj {
    use lean_types::ProdApi;
    let mut st = crate::arith::linear::proof::LeanDecVars(s);
    f(&mut st);
    lean_types::Prod::<lean_obj::Obj, CollectState>::new(lean_obj::Obj::boxed(0), st.0).into_obj()
}

/// `EqCnstr.collectDecVars`'s C entry signature (`CollectDecVarsM`: the decision variables read,
/// the state threaded).
pub fn entry_eq_collect_dec_vars(
    c: EqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::eq(&c, st))
}

/// `CooperSplit.collectDecVars`'s C entry signature.
pub fn entry_cooper_collect_dec_vars(
    c: CooperSplit,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::cooper(&c, st))
}

/// `DvdCnstr.collectDecVars`'s C entry signature.
pub fn entry_dvd_collect_dec_vars(
    c: DvdCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::dvd(&c, st))
}

/// `LeCnstr.collectDecVars`'s C entry signature.
pub fn entry_le_collect_dec_vars(
    c: LeCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::le(&c, st))
}

/// `DiseqCnstr.collectDecVars`'s C entry signature.
pub fn entry_diseq_collect_dec_vars(
    c: DiseqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::diseq(&c, st))
}

/// `UnsatProof.collectDecVars`'s C entry signature.
pub fn entry_unsat_proof_collect_dec_vars(
    h: UnsatProof,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::unsat_into(&h, st))
}

/// `getRingContext` (private): the ring context of the proof.
pub fn entry_get_ring_context(m: &mut PM<'_>) -> Res<Expr> {
    Ok(m.ctx().ring_ctx().clone())
}

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.Arith.Cutsat.UnsatProof.toExprProof` on v4.35: its compiled original.
        fn held_4_35_unsat_proof_to_expr_proof_safe(g: & mut GoalM < '_ >, h: UnsatProof) -> Res < Expr > = "l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_toExprProof"(h, g..10);
        /// `_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.EqCnstr.toExprProofImpl` on v4.35: its compiled original.
        fn held_4_35_eq_to_expr_proof(m: & mut PM < '_ >, c2: EqCnstr) -> Res < Expr > = "lean_cutsat_eq_cnstr_to_proof"(c2, m..12);
    }
}
// ---- end of port-drift --route v4.35 ----
