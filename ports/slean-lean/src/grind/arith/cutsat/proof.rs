//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Proof.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the proof terms of cutsat's justifications
//! (`EqCnstr`/`DvdCnstr`/`LeCnstr`/`DiseqCnstr`/`CooperSplit`/`UnsatProof` `toExprProof`), the
//! multiplication/division/modulo/power equalities, the disjunctions of `orHull`, the `ProofM`
//! helpers (epochs, split depths, variable lookup, the pointer-keyed cache, the per-epoch
//! declarations, the variable contexts allocated on demand), the facts hoisted to enclosing case
//! splits, `mkProof` (the variables renamed and the declarations inlined, the variable contexts
//! hoisted or bound as `let`s), and `collectDecVars`.
//!
//! Every `(← …)` of a Lean `mkAppN` runs in source order here too: declarations get fresh free
//! variables in that order.
//!
//! Safe code over IR's `CutsatProofM` handle, lean-types views and lean-containers;
//! entries from export!.

use super::util::{
    at, denote_poly, dvd_throw_unexpected, eq_throw_unexpected, gcd_coeffs_prime, get, idx,
};
use crate::data::vocab::expr3::mk_int_lit;
use crate::grind::handles::{Res, meta, panic_m, throw_error, trace};
use crate::grind::meta_calls::mk_eq_refl;
use lean_obj::{Int, LArray, LString, Nat, Value};
use lean_types::init::core::NonScalar;
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::object_ptr::ObjectPtr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{
    CachedProof, CtxKey, CtxVar, HoistedFact, MulEqProof, MulEqProofView,
};
use lean_types::lean::meta::tactic::grind::types::{Goal, HoistKey};
use slean_init::arith::init::data::int::linear as poly_ops;
use slean_rt::containers::key::Instances;
use slean_rt::containers::{HashMapExt, PersistentArrayExt, PersistentHashMapExt};

use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::EpochDecls;

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::name;
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr};
use crate::sym::expr_match::safe::{app_of, spine};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplit, CooperSplitProofView, DiseqCnstr, DiseqCnstrProofView, DvdCnstr,
    DvdCnstrProofView, EqCnstr, EqCnstrProofView, LeCnstr, LeCnstrProofView, OrHullAlt, OrHullKind,
    State as CState, UnsatProof, UnsatProofView,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CutsatProofM, GoalM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, Option as LOption, Prod};

name! {
    LINEAR = "Int.Internal.Linear",
    NORM_INT_K = "Lean.Grind.CommRing.norm_int_k",
    TO_NAT_NONNEG = "Nat.ToInt.toNat_nonneg",
    EQ_REFL = "Eq.refl",
    INT = "Int",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    AND = "And",
    AND_LEFT = "And.left",
    AND_RIGHT = "And.right",
    OR = "Or",
    OR_ELIM = "Or.elim",
    POLY_DENOTE_PRIME = "Int.Internal.Linear.Poly.denote'",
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
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

fn goal<'b, 'a>(m: &'b mut PM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut().inner_mut()
}

fn idx_opt(n: &Nat) -> Option<usize> {
    n.to_small()
}

fn nat_msg(n: &Nat) -> lean_types::lean::message::MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `withPrevEpoch k` (private): `k` in the epoch before the current one.
fn with_prev_epoch<R>(m: &mut PM<'_>, k: impl FnOnce(&mut PM<'_>) -> Res<R>) -> Res<R> {
    let c = m.ctx().clone();
    let e = c.epoch().sub(&Nat::small(1));
    let c2 = c.with_epoch(e);
    m.with_ctx(&c2, |m| k(m))
}

/// `cutsatExt.getStateCore goal`: cutsat's state in `goal`.
fn cutsat_state_of(goal: &Goal) -> CState {
    let id = super::util::ext_id();
    CState::cast_ref(
        goal.to_goal_state()
            .sstates()
            .get(id)
            .expect("cutsat's solver state"),
    )
    .clone()
}

/// `State.getEpochVars? s epoch` (private): the variables of epoch `epoch` in `s`, when `s` has
/// this epoch.
fn get_epoch_vars_q(s: &CState, epoch: &Nat) -> Option<Vars> {
    let history = PersistentArray::<Prod<Vars, VarMap>>::cast_ref(s.vars_history());
    let n = PersistentArrayExt::size(history);
    if *epoch == Nat::small(n) {
        Some(Vars::cast_ref(s.vars()).clone())
    } else {
        idx_opt(epoch)
            .filter(|&e| e < n)
            .map(|e| at(history, e).fst().clone())
    }
}

/// `getEpochVarsOf goal epoch` (private): the variables of epoch `epoch` in `goal`.
fn get_epoch_vars_of(g: &mut GoalM<'_>, gl: &Goal, epoch: &Nat) -> Res<Vars> {
    match get_epoch_vars_q(&cutsat_state_of(gl), epoch) {
        Some(vars) => Ok(vars),
        None => throw_error(
            g,
            m!(
                "`grind` internal error, cutsat epoch ",
                nat_msg(epoch),
                " is not available"
            ),
        ),
    }
}

/// `getEpochVars epoch` (private): the variables of epoch `epoch` in the current goal.
fn get_epoch_vars(g: &mut GoalM<'_>, epoch: &Nat) -> Res<Vars> {
    let gl = g.with_state(|gl| gl.clone());
    get_epoch_vars_of(g, &gl, epoch)
}

/// `getCurrVars` (private): the variables of the current epoch.
fn get_curr_vars(m: &mut PM<'_>) -> Res<Vars> {
    let epoch = m.ctx().epoch().clone();
    get_epoch_vars(goal(m), &epoch)
}

/// `getContext` (private): the auxiliary free variable for the variable context of the current
/// split depth and epoch (see `mkProof`), allocated on first use.
fn get_context(m: &mut PM<'_>) -> Res<Expr> {
    let key = CtxKey::mk(m.ctx().depth().clone(), m.ctx().epoch().clone());
    if let Some(ctx) = m.inner_mut().with_state(|s| s.ctxs().get(&key).cloned()) {
        return Ok(ctx.fvar().clone());
    }
    let fvar = fresh_fvar(m);
    let v = CtxVar::mk(fvar.clone());
    m.inner_mut()
        .state()
        .update(move |s| s.clone().with_ctxs(s.ctxs().clone().insert(key, v)));
    Ok(fvar)
}

/// `getRingContext` (private): the auxiliary free variable for the `CommRing` variable context of
/// the current split depth, allocated on first use (see `mkProof`).
fn get_ring_context(m: &mut PM<'_>) -> Res<Expr> {
    let depth = m.ctx().depth().clone();
    if let Some(ctx) = m
        .inner_mut()
        .with_state(|s| s.ring_ctxs().get(&depth).cloned())
    {
        return Ok(ctx.fvar().clone());
    }
    let fvar = fresh_fvar(m);
    let v = CtxVar::mk(fvar.clone());
    m.inner_mut().state().update(move |s| {
        s.clone()
            .with_ring_ctxs(s.ring_ctxs().clone().insert(depth, v))
    });
    Ok(fvar)
}

/// `getVarMap` (private).
fn get_var_map(m: &mut PM<'_>) -> Res<VarMap> {
    let s = get(goal(m))?;

    {
        let epoch = m.ctx().epoch().clone();
        let history = PersistentArray::<Prod<Vars, VarMap>>::cast_ref(s.vars_history()).clone();
        if epoch == Nat::small(PersistentArrayExt::size(&history)) {
            Ok(VarMap::cast_ref(s.var_map()).clone())
        } else {
            Ok(at(&history, idx(&epoch)).snd().clone())
        }
    }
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

type Cache = HashMap<Boxed<u64>, CachedProof>;

/// `caching c k` (private): `k`'s proof, cached by `c`'s address (`ptrAddrUnsafe c >>> 2`) with the
/// split depth of the goal where it was built; a cached proof is reused at that depth and below.
fn caching(
    m: &mut PM<'_>,
    c: &lean_obj::Obj,
    k: impl FnOnce(&mut PM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let addr = Boxed::new((c.addr() as u64) >> 2);
    let depth = m.ctx().depth().clone();
    if let Some(cached) = m.inner_mut().with_state(|s| s.cache().get(&addr).cloned())
        && *cached.depth() <= depth
    {
        return Ok(cached.proof().clone());
    }
    let proof = k(m)?;
    let entry = CachedProof::mk(depth, proof.clone());
    // In place: the cache (a `Std.HashMap`) taken out of the exclusive state, not cloned (a
    // shared `Std.HashMap` insert copies the whole map).
    m.inner_mut().state().update(move |s| {
        crate::core::rt::fields::modify_field(
            s,
            0,
            |s| lean_obj::Value::as_obj(s.cache()),
            |c| lean_obj::Value::into_obj(Cache::from_obj(c).insert(addr, entry)),
        )
    });
    Ok(proof)
}

/// `withGoalAtDepth depth k` (private): `k` with the state of the goal of the enclosing case split
/// at `depth`. The goal stack is not changed, so declarations can still be hoisted to all enclosing
/// case splits of the goal being proved; neither is the local context, which extends the one of
/// the goal at `depth`.
fn with_goal_at_depth<R>(
    m: &mut PM<'_>,
    depth: &Nat,
    k: impl FnOnce(&mut PM<'_>) -> Res<R>,
) -> Res<R> {
    if depth == m.ctx().depth() {
        return k(m);
    }
    let gl = goal(m).with_state(|gl| gl.clone());
    let stack = gl.to_goal_state().goal_stack().clone();
    let Some(entry) = idx_opt(depth).and_then(|d| stack.get(d)).cloned() else {
        return throw_error(
            goal(m),
            m!(
                "`grind` internal error, no case split at depth ",
                nat_msg(depth)
            ),
        );
    };
    let s = entry.snd().clone().with_goal_stack(stack);
    goal(m).state().update(move |cur| cur.with_to_goal_state(s));
    let c2 = m.ctx().clone().with_depth(depth.clone());
    let r = m.with_ctx(&c2, |m| k(m));
    goal(m).state().set(gl);
    r
}

/// `hoisting c depth? p type k` (private): when `c` was stored in the goal of an enclosing case
/// split at depth `depth?`, a free variable for its proof in that goal, shared by all subgoals of
/// the case split (`Grind.reserveHoistedDecl`); otherwise `k`. The proof is `k` run in the goal of
/// the case split, declared after the facts it uses, and states `type e` with `e` the denotation of
/// `p` over the variables of the current epoch; a proof that is a free variable (e.g., a
/// hypothesis) is returned without a declaration. Nothing is hoisted while a proof that abstracts
/// a decision variable of the search is being built (`underDecVar`). `depth?` may exceed the depth
/// of the goal whose state is used (the goal stack of a stuck subgoal is truncated when its case
/// split completes): that depth is used instead.
fn hoisting(
    m: &mut PM<'_>,
    c: &lean_obj::Obj,
    depth_q: &LOption<Nat>,
    p: &Poly,
    ty: impl FnOnce(Expr) -> Expr,
    k: impl FnOnce(&mut PM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let Some(depth) = depth_q.get().cloned() else {
        return k(m);
    };
    let cur = m.ctx().depth().clone();
    let depth = if depth <= cur { depth } else { cur };
    let stack_depth = crate::grind::hoist::get_goal_stack_depth(goal(m))?;
    if !(depth < stack_depth && !m.ctx().under_dec_var()) {
        return k(m);
    }
    let key = HoistKey::ptr(ObjectPtr::mk(NonScalar::from_obj(c.clone())));
    if let Some(fvar_id) = crate::grind::hoist::find_hoisted_decl_q(goal(m), &depth, &key)?
        .get()
        .cloned()
    {
        return Ok(Expr::fvar(fvar_id));
    }
    let proof = with_goal_at_depth(m, &depth, k)?;
    if crate::data::vocab::expr::is_fvar(&proof) {
        return Ok(proof);
    }
    let vars = get_curr_vars(m)?;
    let e = denote_poly(&vars, p);
    let (fvar_id, i) = crate::grind::hoist::reserve_hoisted_decl(goal(m), &depth, key, ty(e))?;
    let fact = HoistedFact::mk(depth, i, proof);
    m.inner_mut().state().update(move |s| {
        let facts = s.facts().clone().push(fact);
        s.with_facts(facts)
    });
    Ok(Expr::fvar(fvar_id))
}

fn fresh_fvar(m: &mut PM<'_>) -> Expr {
    let id: FVarId = crate::meta::basic::MetaOps::mk_fresh_fvar_id(meta(goal(m)));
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
    {
        let epoch = idx(m.ctx().epoch());
        let ds = m.inner_mut().with_state(|s| s.decls().get(epoch).cloned());
        let Some(ds) = ds else {
            return panic_m("Error: index out of bounds");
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
    slean_rt::containers::hash_map::raw::find_entry(&ops, map, k)
        .map(|(_, v)| Expr::cast_ref(v).clone())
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
    slean_rt::containers::hash_map::raw::insert(&ops, map, k, v.into_obj(), true)
}

/// `mkVarDecl x` (private).
fn mk_var_decl(m: &mut PM<'_>, x: &Nat) -> Res<Expr> {
    let x2 = x.clone();
    declare_in_epoch(
        m,
        x.as_obj(),
        |ds| ds.var_decls().get(x).cloned(),
        move |ds, v| ds.update_var_decls(|mp| mp.insert(x2, v)),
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

/// `mkPolyRefl p` (private): `Eq.refl p` for the declaration of `p`; the certificate `p = f ...`
/// is checked by definitional equality.
fn mk_poly_refl(m: &mut PM<'_>, p: &Poly) -> Res<Expr> {
    let d = mk_poly_decl(m, p)?;
    let one = List::from_vec(vec![lean_types::lean::level::Level::succ(
        lean_types::lean::level::Level::zero(),
    )]);
    Ok(apps(
        Expr::r#const(EQ_REFL.get().clone(), one),
        [cnst0(C_INT_LIN_POLY.get()), d],
    ))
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
    let inst = if poly {
        (
            slean_init::lean_globals::init::grind::ring::comm_solver::INST_B_EQ_POLY
                .get()
                .as_obj()
                .clone(),
            slean_init::lean_globals::init::grind::ring::comm_solver::INST_HASHABLE_POLY
                .get()
                .as_obj()
                .clone(),
        )
    } else {
        (
            slean_init::lean_globals::init::grind::ring::comm_solver::INST_B_EQ_EXPR
                .get()
                .as_obj()
                .clone(),
            slean_init::lean_globals::init::grind::ring::comm_solver::INST_HASHABLE_EXPR
                .get()
                .as_obj()
                .clone(),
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

/// `Grind.CommRing.norm_int_k rctx (re) (rp) eagerReflBoolTrue` of a `commRingNorm` step.
fn ring_norm(
    m: &mut PM<'_>,
    e: &lean_types::init::grind::ring::comm_solver::Expr,
    p: &lean_types::init::grind::ring::comm_solver::Poly,
) -> Res<Expr> {
    let rctx = get_ring_context(m)?;
    let re = mk_ring_decl(m, e.as_obj(), false)?;
    let rp = mk_ring_decl(m, p.as_obj(), true)?;
    Ok(apps(
        Expr::r#const(NORM_INT_K.get().clone(), List::nil()),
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

/// `mkOrHullAltProof q d h alt` (private): a proof of `q.denote' ctx ≤ 0` given `h : d`, where
/// `q` is the declaration of an `.orHull` constraint and `alt` the disjunct `d` stands for.
fn mk_or_hull_alt_proof(m: &mut PM<'_>, q: &Expr, d: Expr, h: Expr, alt: &OrHullAlt) -> Res<Expr> {
    let (mut d, mut h) = (d, h);
    for right in alt.path().iter() {
        let (head, args) = spine(&d);
        let Some([a, b]) = app_of(&head, &args, AND.get(), 2) else {
            return throw_error(
                goal(m),
                m!(
                    "`grind` internal error, conjunction expected",
                    indent_expr(&d)
                ),
            );
        };
        let (a, b) = (a.clone(), b.clone());
        (d, h) = if right.get() {
            let h2 = apps(cnst0(AND_RIGHT.get()), [a, b.clone(), h]);
            (b, h2)
        } else {
            let h2 = apps(cnst0(AND_LEFT.get()), [a.clone(), b, h]);
            (a, h2)
        };
    }
    if let Some(thm) = alt.to_int_thm_q().get() {
        h = Expr::app(thm.clone(), h);
    }
    let p = poly_ops::expr_norm(&lean_types::init::data::int::linear::Expr::sub(
        alt.lhs().clone(),
        alt.rhs().clone(),
    ));
    let ctx = get_context(m)?;
    let lhs = mk_expr_decl(m, alt.lhs())?;
    let rhs = mk_expr_decl(m, alt.rhs())?;
    let p_decl = mk_poly_decl(m, &p)?;
    match alt.kind() {
        OrHullKind::Le => {
            let refl = mk_poly_refl(m, &p)?;
            let hp = apps(
                lin("le_norm_expr_rfl"),
                [ctx.clone(), lhs, rhs, p_decl.clone(), refl, h],
            );
            Ok(apps(
                lin("le_weaken"),
                [ctx, p_decl, q.clone(), i(alt.k()), refl_true(), hp],
            ))
        }
        kind => {
            let refl = mk_poly_refl(m, &p)?;
            let hp = apps(
                lin("eq_norm_expr_rfl"),
                [ctx.clone(), lhs, rhs, p_decl.clone(), refl, h],
            );
            let thm = if matches!(kind, OrHullKind::Eq) {
                "eq_le_weaken"
            } else {
                "eq_le_weaken_neg"
            };
            Ok(apps(
                lin(thm),
                [ctx, p_decl, q.clone(), i(alt.k()), refl_true(), hp],
            ))
        }
    }
}

/// `mkOrHullProof q motive e h alts` (private): a proof of `motive := q.denote' ctx ≤ 0` given
/// `h : e`, by cases on the disjunction `e`.
fn mk_or_hull_proof(
    m: &mut PM<'_>,
    q: &Expr,
    motive: &Expr,
    e: Expr,
    h: Expr,
    alts: &[OrHullAlt],
) -> Res<Expr> {
    match alts {
        [] => throw_error(goal(m), m!("`grind` internal error, empty disjunction")),
        [alt] => mk_or_hull_alt_proof(m, q, e, h, alt),
        [alt, rest @ ..] => {
            let (head, args) = spine(&e);
            let Some([a, b]) = app_of(&head, &args, OR.get(), 2) else {
                return throw_error(
                    goal(m),
                    m!(
                        "`grind` internal error, disjunction expected",
                        indent_expr(&e)
                    ),
                );
            };
            let (a, b) = (a.clone(), b.clone());
            let f = mk_or_hull_alt_proof(m, q, a.clone(), Expr::bvar(Nat::small(0)), alt)?;
            let g = mk_or_hull_proof(m, q, motive, b.clone(), Expr::bvar(Nat::small(0)), rest)?;
            Ok(apps(
                cnst0(OR_ELIM.get()),
                [
                    a.clone(),
                    b.clone(),
                    motive.clone(),
                    h,
                    Expr::lam(H.get().clone(), a, f, BinderInfo::Default),
                    Expr::lam(H.get().clone(), b, g, BinderInfo::Default),
                ],
            ))
        }
    }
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
                    "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.mkMulEqProof {MODULE}:360:4: assertion violation: a? == some a\n    "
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
    if !crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int(meta(goal(m)), inst)? {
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
    let Some(a_val) = crate::meta::lit_values::exports::get_int_value_q(meta(goal(m)), a.clone())?
        .get()
        .cloned()
    else {
        let (decl, line) = if div {
            ("mkDivEqProof", 409)
        } else {
            ("mkModEqProof", 424)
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
            [int_type(), crate::data::vocab::expr3::mk_int_lit(ka)],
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
            [int_type(), crate::data::vocab::expr3::mk_int_lit(&kb_int)],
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
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.EqCnstr.toExprProofImpl", symbol = "lean_cutsat_eq_cnstr_to_proof", monad = CutsatProofM, owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], boxed)]
pub fn eq_to_expr_proof(m: &mut PM<'_>, c2: EqCnstr) -> Res<Expr> {
    let key = c2.as_obj().clone();
    caching(m, &key, |m| {
        let ty = |e: Expr| crate::data::vocab::expr3::mk_int_eq(e, mk_int_lit(&Int::from_i64(0)));
        hoisting(m, &key, c2.depth_q(), c2.p(), ty, |m| {
            eq_to_expr_proof_core(m, c2.clone())
        })
    })
}

/// `EqCnstr.toExprProofImpl`'s body (under `caching` and `hoisting`).
fn eq_to_expr_proof_core(m: &mut PM<'_>, c2: EqCnstr) -> Res<Expr> {
    {
        let c3 = c2.clone();
        trace(goal(m), CLS_PROOF.get(), |g| {
            crate::grind::arith::cutsat::util::eq_pp(g, c3)
        })?;
        let p2 = c2.p().clone();
        match c2.h().view() {
            EqCnstrProofView::Core0 { a, zero } => {
                crate::grind::proof::mk_eq_proof(goal(m), a.clone(), zero.clone())
            }
            EqCnstrProofView::Core { a, b, p1, p2: q2 } => {
                let h = crate::grind::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, p1)?;
                let d2 = mk_poly_decl(m, q2)?;
                let d3 = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                Ok(apps(lin("eq_of_core_rfl"), [ctx, d1, d2, d3, r, h]))
            }
            EqCnstrProofView::CoreToInt {
                a,
                b,
                to_int_thm,
                lhs,
                rhs,
            } => {
                let he = crate::grind::proof::mk_eq_proof(goal(m), a.clone(), b.clone())?;
                let h = Expr::app(to_int_thm.clone(), he);
                let ctx = get_context(m)?;
                let el = mk_expr_decl(m, lhs)?;
                let er = mk_expr_decl(m, rhs)?;
                let d = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                Ok(apps(lin("eq_norm_expr_rfl"), [ctx, el, er, d, r, h]))
            }
            EqCnstrProofView::Hyp { h, lhs, rhs } => {
                let ctx = get_context(m)?;
                let el = mk_expr_decl(m, lhs)?;
                let er = mk_expr_decl(m, rhs)?;
                let d = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                Ok(apps(
                    lin("eq_norm_expr_rfl"),
                    [ctx, el, er, d, r, h.clone()],
                ))
            }
            EqCnstrProofView::Defn { e, p } => {
                let x = get_var_of(m, e)?;
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, &x)?;
                let pd = mk_poly_decl(m, p)?;
                let d = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                let er = mk_eq_refl(meta(goal(m)), e.clone())?;
                Ok(apps(lin("eq_def_rfl"), [ctx, xv, pd, d, r, er]))
            }
            EqCnstrProofView::DefnExpr { h, x, e_prime } => {
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let ed = mk_expr_decl(m, e_prime)?;
                let d = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                Ok(apps(lin("eq_def'_rfl"), [ctx, xv, ed, d, r, h.clone()]))
            }
            EqCnstrProofView::Norm { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("eq_norm_rfl"), [ctx, d1, d2, r, hc]))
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
                let r = mk_poly_refl(m, &p2)?;
                let h1 = eq_to_expr_proof(m, c1.clone())?;
                let h2 = eq_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("eq_eq_subst'_rfl"),
                    [ctx, i(&a), i(&b), d1, d2, d3, r, h1, h2],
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
            EqCnstrProofView::OfDvdDiv { c, e, x, t } => {
                let ctx = get_context(m)?;
                let ed = mk_expr_decl(m, e)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let xv = mk_var_decl(m, x)?;
                let tr = mk_eq_refl(meta(goal(m)), t.clone())?;
                let hc = dvd_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("eq_of_dvd_ediv"),
                    [ctx, i(c.d()), ed, d1, d2, xv, tr, refl_true(), hc],
                ))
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
                p,
                re,
                rp,
                p_prime,
            } => {
                let h = ring_norm(m, re, rp)?;
                let x = get_var_of(m, e)?;
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, &x)?;
                let d1 = mk_poly_decl(m, p)?;
                let d2 = mk_poly_decl(m, p_prime)?;
                let d3 = mk_poly_decl(m, &p2)?;
                let r = mk_eq_refl(meta(goal(m)), e.clone())?;
                Ok(apps(
                    lin("eq_def_norm"),
                    [ctx, xv, d1, d2, d3, refl_true(), r, h],
                ))
            }
            EqCnstrProofView::DefnExprCommRing {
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
    }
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
        let d = i(c2.d());
        let ty = move |e: Expr| crate::data::vocab::expr3::mk_int_dvd(d, e);
        hoisting(m, &key, c2.depth_q(), c2.p(), ty, |m| {
            dvd_to_expr_proof_core(m, c2.clone())
        })
    })
}

/// `DvdCnstr.toExprProof`'s body (under `caching` and `hoisting`).
fn dvd_to_expr_proof_core(m: &mut PM<'_>, c2: DvdCnstr) -> Res<Expr> {
    {
        let c3 = c2.clone();
        trace(goal(m), CLS_PROOF.get(), |g| {
            crate::grind::arith::cutsat::util::dvd_pp(g, c3)
        })?;
        let (d2, p2) = (c2.d().clone(), c2.p().clone());
        match c2.h().view() {
            DvdCnstrProofView::Core { e } => {
                let h = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                crate::meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), h)
            }
            DvdCnstrProofView::CoreOfNat { e, thm, d, a } => {
                let he = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                let he = crate::meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), he)?;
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
            DvdCnstrProofView::BmodCoeffs { c, a } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hc = dvd_to_expr_proof(m, c.clone())?;
                Ok(apps(
                    lin("dvd_bmod_coeffs"),
                    [ctx, i(c.d()), d1, d3, i(a), refl_true(), hc],
                ))
            }
            DvdCnstrProofView::SolveCombine { c1, c2: c22 } => {
                let (dd1, a1) = dvd_get_d_a(goal(m), c1)?;
                let (dd2, a2) = dvd_get_d_a(goal(m), c22)?;
                let r = crate::grind::arith::util::gcd_ext(&a1.mul(&dd2), &a2.mul(&dd1));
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
            DvdCnstrProofView::OfEqZero { c } => {
                let ctx = get_context(m)?;
                let d3 = mk_poly_decl(m, &p2)?;
                let hc = eq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("dvd_of_eq_zero"), [ctx, i(&d2), d3, hc]))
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
    }
}

/// `LeCnstr.toExprProof c'` (private).
fn le_to_expr_proof(m: &mut PM<'_>, c2: LeCnstr) -> Res<Expr> {
    let key = c2.as_obj().clone();
    caching(m, &key, |m| {
        let ty = |e: Expr| crate::data::vocab::expr3::mk_int_le(e, mk_int_lit(&Int::from_i64(0)));
        hoisting(m, &key, c2.depth_q(), c2.p(), ty, |m| {
            le_to_expr_proof_core(m, c2.clone())
        })
    })
}

/// `LeCnstr.toExprProof`'s body (under `caching` and `hoisting`).
fn le_to_expr_proof_core(m: &mut PM<'_>, c2: LeCnstr) -> Res<Expr> {
    {
        let c3 = c2.clone();
        trace(goal(m), CLS_PROOF.get(), |g| {
            crate::grind::arith::cutsat::util::le_pp(g, c3)
        })?;
        let p2 = c2.p().clone();
        match c2.h().view() {
            LeCnstrProofView::Core { e } => {
                let h = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                crate::meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), h)
            }
            LeCnstrProofView::CoreNeg { e, p } => {
                let he = crate::grind::goal_types::mk_eq_false_proof(goal(m), e.clone())?;
                let h = crate::meta::app_builder::exports::mk_of_eq_false(meta(goal(m)), he)?;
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
                    let he = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                    crate::meta::app_builder::exports::mk_of_eq_true_core_e(e.clone(), he)
                } else {
                    let he = crate::grind::goal_types::mk_eq_false_proof(goal(m), e.clone())?;
                    crate::meta::app_builder::exports::mk_of_eq_false_core_e(e.clone(), he)
                };
                let h = Expr::app(to_int_thm.clone(), h);
                let ctx = get_context(m)?;
                let el = mk_expr_decl(m, lhs)?;
                let er = mk_expr_decl(m, rhs)?;
                let d = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                Ok(apps(lin("le_norm_expr_rfl"), [ctx, el, er, d, r, h]))
            }
            LeCnstrProofView::CoreExpr { e, pos, lhs, rhs } => {
                if pos {
                    let he = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                    let h = crate::meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), he)?;
                    let ctx = get_context(m)?;
                    let el = mk_expr_decl(m, lhs)?;
                    let er = mk_expr_decl(m, rhs)?;
                    let d = mk_poly_decl(m, &p2)?;
                    let r = mk_poly_refl(m, &p2)?;
                    Ok(apps(lin("le_norm_expr_rfl"), [ctx, el, er, d, r, h]))
                } else {
                    let he = crate::grind::goal_types::mk_eq_false_proof(goal(m), e.clone())?;
                    let h = crate::meta::app_builder::exports::mk_of_eq_false(meta(goal(m)), he)?;
                    let ctx = get_context(m)?;
                    let el = mk_expr_decl(m, lhs)?;
                    let er = mk_expr_decl(m, rhs)?;
                    let d = mk_poly_decl(m, &p2)?;
                    Ok(apps(
                        lin("not_le_norm_expr"),
                        [ctx, el, er, d, refl_true(), h],
                    ))
                }
            }
            LeCnstrProofView::OfNatNonneg { a } => Ok(Expr::app(
                Expr::r#const(TO_NAT_NONNEG.get().clone(), List::nil()),
                a.clone(),
            )),
            LeCnstrProofView::Hyp { h, lhs, rhs } => {
                let ctx = get_context(m)?;
                let el = mk_expr_decl(m, lhs)?;
                let er = mk_expr_decl(m, rhs)?;
                let d = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                Ok(apps(
                    lin("le_norm_expr_rfl"),
                    [ctx, el, er, d, r, h.clone()],
                ))
            }
            LeCnstrProofView::Bound { h } => Ok(h.clone()),
            LeCnstrProofView::Dec { h } => Ok(Expr::fvar(h.clone())),
            LeCnstrProofView::Norm { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                let hc = le_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("le_norm_rfl"), [ctx, d1, d2, r, hc]))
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
                let r = mk_poly_refl(m, &p2)?;
                let h1 = le_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(lin("le_combine_rfl"), [ctx, d1, d2, d3, r, h1, h2]))
            }
            LeCnstrProofView::CombineDivCoeffs { c1, c2: c22, k } => {
                let p = poly_ops::combine(
                    poly_ops::mul(
                        c1.p().clone(),
                        &poly_ops::lead_coeff(c22.p()).nat_abs().to_int(),
                    ),
                    poly_ops::mul(
                        c22.p().clone(),
                        &poly_ops::lead_coeff(c1.p()).nat_abs().to_int(),
                    ),
                );
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let dp = mk_poly_decl(m, &p)?;
                let d3 = mk_poly_decl(m, &p2)?;
                let rp = mk_poly_refl(m, &p)?;
                let r3 = mk_poly_refl(m, &p2)?;
                let h1 = le_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("le_combine_coeff_rfl"),
                    [ctx, d1, d2, dp, d3, i(k), rp, refl_true(), r3, h1, h2],
                ))
            }
            LeCnstrProofView::Subst { x, c1, c2: c22 } => {
                let a = poly_ops::coeff(c1.p(), x);
                let thm = if a >= Int::from_i64(0) {
                    "eq_le_subst_nonneg_rfl"
                } else {
                    "eq_le_subst_nonpos_rfl"
                };
                let ctx = get_context(m)?;
                let xv = mk_var_decl(m, x)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                let h1 = eq_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin(thm),
                    [ctx, xv, d1, d2, d3, refl_true(), r, h1, h2],
                ))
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
            LeCnstrProofView::DvdTightMod { c1, c2: c22, t, g } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c1.p())?;
                let d2 = mk_poly_decl(m, c22.p())?;
                let d3 = mk_poly_decl(m, &p2)?;
                let h1 = dvd_to_expr_proof(m, c1.clone())?;
                let h2 = le_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("dvd_le_tight_mod"),
                    [ctx, i(c1.d()), d1, d2, d3, i(t), i(g), refl_true(), h1, h2],
                ))
            }
            LeCnstrProofView::OfDiseqSplit { c1, dec_var, h, .. } => {
                let q2 = poly_ops::add_const(c1.p().clone(), &Int::from_i64(1));
                let h_false = with_under_dec_var(m, |m| unsat_to_expr_proof_core(m, h.clone()))?;
                let lhs = denote_expr_using_curr_vars(m, &q2)?;
                let ty = crate::data::vocab::expr3::mk_int_le(
                    lhs,
                    crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0)),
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
            LeCnstrProofView::OrHull { e, alts } => {
                let q = mk_poly_decl(m, &p2)?;
                let ctx = get_context(m)?;
                let motive = crate::data::vocab::expr3::mk_int_le(
                    apps(cnst0(POLY_DENOTE_PRIME.get()), [ctx, q.clone()]),
                    mk_int_lit(&Int::from_i64(0)),
                );
                let he = crate::grind::goal_types::mk_eq_true_proof(goal(m), e.clone())?;
                let h = crate::meta::app_builder::exports::mk_of_eq_true(meta(goal(m)), he)?;
                let alts: Vec<OrHullAlt> = alts.iter().cloned().collect();
                mk_or_hull_proof(m, &q, &motive, e.clone(), h, &alts)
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
    }
}

/// `withReader ({ · with underDecVar := true }) k`: `k` building a proof that abstracts a decision
/// variable of the search (see `hoisting`).
fn with_under_dec_var<R>(m: &mut PM<'_>, k: impl FnOnce(&mut PM<'_>) -> Res<R>) -> Res<R> {
    let c2 = m.ctx().clone().with_under_dec_var(true);
    m.with_ctx(&c2, |m| k(m))
}

/// `DiseqCnstr.toExprProof c'` (private).
fn diseq_to_expr_proof(m: &mut PM<'_>, c2: DiseqCnstr) -> Res<Expr> {
    let key = c2.as_obj().clone();
    caching(m, &key, |m| {
        let ty = |e: Expr| {
            crate::data::vocab::expr3::mk_not(crate::data::vocab::expr3::mk_int_eq(
                e,
                mk_int_lit(&Int::from_i64(0)),
            ))
        };
        hoisting(m, &key, c2.depth_q(), c2.p(), ty, |m| {
            diseq_to_expr_proof_core(m, c2.clone())
        })
    })
}

/// `DiseqCnstr.toExprProof`'s body (under `caching` and `hoisting`).
fn diseq_to_expr_proof_core(m: &mut PM<'_>, c2: DiseqCnstr) -> Res<Expr> {
    {
        let p2 = c2.p().clone();
        match c2.h().view() {
            DiseqCnstrProofView::Core0 { a, zero } => {
                crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), zero.clone())
            }
            DiseqCnstrProofView::Core { a, b, p1, p2: q2 } => {
                let h = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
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
                let he = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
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
            DiseqCnstrProofView::Norm { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let r = mk_poly_refl(m, &p2)?;
                let hc = diseq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("diseq_norm_rfl"), [ctx, d1, d2, r, hc]))
            }
            DiseqCnstrProofView::Neg { c } => {
                let ctx = get_context(m)?;
                let d1 = mk_poly_decl(m, c.p())?;
                let d2 = mk_poly_decl(m, &p2)?;
                let hc = diseq_to_expr_proof(m, c.clone())?;
                Ok(apps(lin("diseq_neg"), [ctx, d1, d2, refl_true(), hc]))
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
                let r = mk_poly_refl(m, &p2)?;
                let h1 = eq_to_expr_proof(m, c1.clone())?;
                let h2 = diseq_to_expr_proof(m, c22.clone())?;
                Ok(apps(
                    lin("eq_diseq_subst_rfl"),
                    [ctx, xv, d1, d2, d3, refl_true(), r, h1, h2],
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
    }
}

/// `CooperSplit.toExprProof s` (private).
fn cooper_to_expr_proof(m: &mut PM<'_>, s: CooperSplit) -> Res<Expr> {
    let key = s.as_obj().clone();
    caching(m, &key, |m| match s.h().view() {
        CooperSplitProofView::Dec { h } => Ok(Expr::fvar(h.clone())),
        CooperSplitProofView::Last { hs, .. } => {
            let hs = hs.clone();
            let (c1, c22, c3, left) = pred_parts(&s);
            let n = crate::grind::arith::cutsat::util::cooper_num_cases(s.pred());
            if Nat::small(hs.len() + 1) != n {
                let pp1 = crate::grind::arith::cutsat::util::le_pp(goal(m), c1.clone())?;
                let pp2 = crate::grind::arith::cutsat::util::le_pp(goal(m), c22.clone())?;
                let pp3 = match &c3 {
                    Some(c3) => crate::grind::arith::cutsat::util::dvd_pp(goal(m), c3.clone())?,
                    None => m!(""),
                };
                return throw_error(
                    goal(m),
                    m!(
                        "`grind` internal error, unexpected number of cases at `CooperSplit` hs.size: ",
                        crate::core::rt::message::of_text(&hs.len().to_string()),
                        ", n: ",
                        crate::core::rt::message::of_text(&n.to_string()),
                        ", left: ",
                        crate::core::rt::message::of_text(if left { "true" } else { "false" }),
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
                let h = with_under_dec_var(m, |m| unsat_to_expr_proof_core(m, c))?;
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
            let r = crate::grind::arith::util::gcd_ext(cc, &d);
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

    pub(crate) use crate::grind::arith::linear::proof::DecVarsSink as Sink;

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
            V::OfZeroDvd { c } | V::OfDvdDiv { c, .. } => dvd(c, st),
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
            | V::DivCoeffs { c }
            | V::BmodCoeffs { c, .. } => dvd(c, st),
            V::OfEqZero { c } => eq(c, st),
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
            V::DvdTightMod { c1, c2, .. } => {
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
// `mkProof`: the variables renamed, the declarations inlined, the variable contexts hoisted or
// bound as `let`s; then `UnsatProof.toExprProof` and `setInconsistent`.
// ---------------------------------------------------------------------------------------------

name! {
    C_INT = "Int",
    C_RARRAY = "Lean.RArray",
    C_INT_LIN_POLY = "Int.Internal.Linear.Poly",
    N_CTX_CTX = "ctx",
    N_CTX_RCTX = "rctx",
}

fn cnst0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `ctxType` (private): `RArray Int`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.ctxType",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof"
)]
pub fn ctx_type() -> Expr {
    Expr::app(
        Expr::r#const(
            C_RARRAY.get().clone(),
            List::from_vec(vec![lean_types::lean::level::Level::zero()]),
        ),
        cnst0(C_INT.get()),
    )
}

/// `getCtxDepth depth epoch vars` (private): the outermost enclosing case split, up to `depth`,
/// whose goal has the cutsat variables `vars` (sorted) in epoch `epoch`; a variable context with
/// these variables can be declared there.
fn get_ctx_depth(g: &mut GoalM<'_>, depth: &Nat, epoch: &Nat, vars: &[Nat]) -> Res<Nat> {
    let Some(max_var) = vars.last() else {
        return Ok(Nat::small(0));
    };
    let stack = g.with_state(|gl| gl.to_goal_state().goal_stack().clone());
    let n = idx_opt(depth).unwrap_or(usize::MAX);
    for (d, entry) in stack.iter().enumerate().take(n) {
        let gl = Goal::mk(entry.snd().clone(), entry.fst().clone());
        if let Some(vs) = get_epoch_vars_q(&cutsat_state_of(&gl), epoch)
            && *max_var < Nat::small(PersistentArrayExt::size(&vs))
        {
            return Ok(Nat::small(d));
        }
    }
    Ok(depth.clone())
}

/// `CommRing.ringExt.getStateCore goal`: the `CommRing` solver state of `goal`.
fn ring_state_of(
    goal: &Goal,
) -> Res<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::State> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
        .get()
        .clone();
    let r = crate::grind::solver_ext::entry_solver_extension_get_state_core(
        ::lean_obj::retype_ref(&ext),
        goal,
    );
    Ok(::lean_obj::retype(
        r.expect("`SolverExtension.getStateCore` does not fail"),
    ))
}

/// `toExpr (e.renameVars varRename)` / `toExpr (p.renameVars varRename)` of a cutsat declaration.
fn lin_value_of(
    k: &lean_obj::Obj,
    poly: bool,
    r: &lean_types::lean::meta::tactic::grind::var_rename::VarRename,
) -> Expr {
    use crate::grind::arith::cutsat::var_rename as vr;
    if poly {
        crate::simp::arith::exports::int_of_poly(vr::poly_rename_vars(Poly::cast_ref(k).clone(), r))
    } else {
        crate::simp::arith::exports::int_of_linear_expr(vr::expr_rename_vars(
            lean_types::init::data::int::linear::Expr::cast_ref(k).clone(),
            r,
        ))
    }
}

/// `mkProof h s` (private): the variables used by `h` and the hoisted facts renamed (one renaming
/// for all proofs: the variables are numbered in creation order, so the variables of an enclosing
/// goal are renamed to a prefix of the renamed variables), the auxiliary free variables of the
/// variables, polynomials and linear expressions (including the `CommRing` ones) replaced with the
/// ground terms of their values in `h` and in the proofs of the hoisted facts, and the variable
/// contexts declared in enclosing case splits (`Grind.hoistDecl`) or bound by `let`s around `h`.
fn mk_proof(
    g: &mut GoalM<'_>,
    h: Expr,
    s: &lean_types::lean::meta::tactic::grind::arith::cutsat::proof::State,
) -> Res<Expr> {
    use crate::grind::arith::cutsat::var_rename as vr;
    use crate::grind::arith::linear::proof::collect_map_vars;
    use crate::grind::var_rename::{
        FoundVars, collect_var, found_vars_to_array, mk_var_rename, rename,
    };
    use crate::sym::arith::var_rename as svr;
    use lean_types::init::data::int::linear::Expr as LinExpr;
    use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly as RingPoly};
    use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::EpochDeclsApi;
    use slean_rt::containers::HashSetExt;
    use slean_rt::containers::hash_map::raw::fold as raw_fold;

    let goal_depth = crate::grind::hoist::get_goal_stack_depth(g)?;
    let mut xs: Vec<Expr> = Vec::new();
    let mut vs: Vec<Expr> = Vec::new();
    let mut epoch_vars: Vec<Vec<Nat>> = Vec::new();
    for ds in s.decls().iter() {
        let var_decls = ds.var_decls().obj().clone();
        let poly_decls = ds.poly_decls().obj().clone();
        let expr_decls = ds.expr_decls().obj().clone();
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
        raw_fold(&var_decls, (), |(), x, fvar| {
            xs.push(Expr::cast_ref(fvar).clone());
            vs.push(nat_to_expr(&rename(&var_rename, Nat::cast_ref(x))));
        });
        raw_fold(&expr_decls, (), |(), e, fvar| {
            xs.push(Expr::cast_ref(fvar).clone());
            vs.push(lin_value_of(e, false, &var_rename));
        });
        raw_fold(&poly_decls, (), |(), p, fvar| {
            xs.push(Expr::cast_ref(fvar).clone());
            vs.push(lin_value_of(p, true, &var_rename));
        });
        epoch_vars.push(vars2.iter().cloned().collect());
    }
    // Variable contexts that cannot be hoisted.
    let mut locals: Vec<(Expr, Name, Vec<Expr>)> = Vec::new();
    let num_epochs = s.decls().len();
    let ctxs: Vec<(CtxKey, CtxVar)> = raw_fold(s.ctxs().obj(), Vec::new(), |mut v, k, x| {
        v.push((CtxKey::cast_ref(k).clone(), CtxVar::cast_ref(x).clone()));
        v
    });
    for (key, cv) in ctxs {
        let (depth, epoch) = (key.depth().clone(), key.epoch().clone());
        // The variables of the goal at `depth` are renamed to the first ones.
        let gl = crate::grind::hoist::get_goal_at_depth(g, &depth)?;
        let num_vars = Nat::small(PersistentArrayExt::size(&get_epoch_vars_of(
            g, &gl, &epoch,
        )?));
        let all = epoch_vars
            .get(idx(&epoch))
            .expect("`epochVars[epoch]!`: every epoch has declarations");
        let vars: Vec<Nat> = all.iter().filter(|x| **x < num_vars).cloned().collect();
        let curr = get_epoch_vars(g, &epoch)?;
        let atoms: Vec<Expr> = vars.iter().map(|x| at(&curr, idx(x))).collect();
        let name = if Nat::small(num_epochs) == epoch.add(&Nat::small(1)) {
            N_CTX_CTX.get().clone()
        } else {
            slean_init::core_data::init::meta::defs::name_append_index_after(
                N_CTX_CTX.get().clone(),
                epoch.clone(),
            )
        };
        let ctx_depth = get_ctx_depth(g, &depth, &epoch, &vars)?;
        if ctx_depth < goal_depth {
            let key = HoistKey::ctx(LArray::from_vec(atoms.clone()));
            let fvar_id = crate::grind::hoist::hoist_decl(
                g,
                &ctx_depth,
                key,
                name,
                ctx_type(),
                move |g| {
                    to_context_expr_core(meta(g), &LArray::from_vec(atoms), &cnst0(C_INT.get()))
                },
                false,
                true,
            )?;
            xs.push(cv.fvar().clone());
            vs.push(Expr::fvar(fvar_id));
        } else {
            locals.push((cv.fvar().clone(), name, atoms));
        }
    }
    if !s.ring_ctxs().is_empty() {
        let Some(ring_id) = get_int_ring_id_q(g)?.get().cloned() else {
            return throw_error(
                g,
                m!("`grind` internal error, cutsat `CommRing` is not available"),
            );
        };
        let ring_vars = {
            use lean_obj::monad::MonadHandle;
            let rctx = lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context::mk(
                ring_id.clone(),
                false,
            );
            let mut rm = lean_obj::monad::ReaderLayer::new(&rctx, g.reborrow());
            let st = crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(&mut rm)?;
            PersistentArray::<Expr>::cast_ref(
                crate::grind::arith::comm_ring::types::comm_ring_state_vars(&st),
            )
            .clone()
        };
        let ring_poly_decls = s.ring_poly_decls().obj().clone();
        let ring_expr_decls = s.ring_expr_decls().obj().clone();
        let used = collect_map_vars(&ring_poly_decls, FoundVars::empty(), |k, s| {
            svr::poly_collect_vars(RingPoly::cast_ref(k), s)
        });
        let used = collect_map_vars(&ring_expr_decls, used, |k, s| {
            svr::expr_collect_vars(RingExpr::cast_ref(k), s)
        });
        let vars2 = found_vars_to_array(&used);
        let var_rename = mk_var_rename(&vars2);
        raw_fold(&ring_expr_decls, (), |(), e, fvar| {
            xs.push(Expr::cast_ref(fvar).clone());
            vs.push(crate::sym::arith::to_expr::of_ring_expr(
                svr::expr_rename_vars(RingExpr::cast_ref(e), &var_rename),
            ));
        });
        raw_fold(&ring_poly_decls, (), |(), p, fvar| {
            xs.push(Expr::cast_ref(fvar).clone());
            vs.push(crate::sym::arith::to_expr::of_poly(svr::poly_rename_vars(
                RingPoly::cast_ref(p),
                &var_rename,
            )));
        });
        let ring_ctxs: Vec<(Nat, CtxVar)> =
            raw_fold(s.ring_ctxs().obj(), Vec::new(), |mut v, k, x| {
                v.push((Nat::cast_ref(k).clone(), CtxVar::cast_ref(x).clone()));
                v
            });
        for (depth, cv) in ring_ctxs {
            let gl = crate::grind::hoist::get_goal_at_depth(g, &depth)?;
            let rs = ring_state_of(&gl)?;
            let ring = crate::grind::arith::comm_ring::types::state_get_ring(&rs, &ring_id);
            let num_vars = Nat::small(PersistentArrayExt::size(PersistentArray::<Expr>::cast_ref(
                crate::grind::arith::comm_ring::types::comm_ring_state_vars(&ring),
            )));
            let atoms: Vec<Expr> = vars2
                .iter()
                .filter(|x| **x < num_vars)
                .map(|x| at(&ring_vars, idx(x)))
                .collect();
            if depth < goal_depth {
                let key = HoistKey::ctx(LArray::from_vec(atoms.clone()));
                let fvar_id = crate::grind::hoist::hoist_decl(
                    g,
                    &depth,
                    key,
                    N_CTX_RCTX.get().clone(),
                    ctx_type(),
                    move |g| {
                        to_context_expr_core(meta(g), &LArray::from_vec(atoms), &cnst0(C_INT.get()))
                    },
                    false,
                    true,
                )?;
                xs.push(cv.fvar().clone());
                vs.push(Expr::fvar(fvar_id));
            } else {
                locals.push((cv.fvar().clone(), N_CTX_RCTX.get().clone(), atoms));
            }
        }
    }
    // Inline the variables, polynomials and linear expressions, and replace the variable contexts
    // with their declarations, in the hoisted facts and in `h`.
    let (xs, vs) = (LArray::from_vec(xs), LArray::from_vec(vs));
    for fact in s.facts().iter() {
        let proof = crate::data::vocab::expr2::replace_fvars(fact.proof(), &xs, &vs);
        crate::grind::hoist::set_hoisted_decl_value(g, fact.depth(), fact.idx(), proof)?;
    }
    // The values of the local contexts do not use each other, so they can be abstracted in a
    // single pass.
    let local_fvars: LArray<Expr> = locals.iter().map(|(f, _, _)| f.clone()).collect();
    let mut h = slean_leanobj::abstract_::abstract_(
        &crate::data::vocab::expr2::replace_fvars(&h, &xs, &vs),
        &local_fvars,
    );
    for (_, name, atoms) in locals.into_iter().rev() {
        let val = to_context_expr_core(meta(g), &LArray::from_vec(atoms), &cnst0(C_INT.get()))?;
        h = Expr::let_e(name, ctx_type(), val, h, false);
    }
    Ok(h)
}

/// `UnsatProof.toExprProof h`: the proof of `False` for the unsatisfiability witness `h`, built in a
/// fresh `ProofM` (the current epoch and split depth, one declaration table per epoch), then
/// `mkProof`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.UnsatProof.toExprProof", boxed)]
pub fn unsat_proof_to_expr_proof_safe(g: &mut GoalM<'_>, h: UnsatProof) -> Res<Expr> {
    use lean_obj::monad::{MonadHandle, ReaderLayer, StateLayer};
    use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{
        Context as PCtx, State as PState,
    };
    let num_epochs = PersistentArrayExt::size(PersistentArray::<Prod<Vars, VarMap>>::cast_ref(
        get(g)?.vars_history(),
    )) + 1;
    let depth = crate::grind::hoist::get_goal_stack_depth(g)?;
    let pctx = PCtx::mk(Nat::small(num_epochs - 1), depth, false);
    let e8 = || slean_rt::containers::hash_map::raw::empty(8);
    let empty_decls = || {
        EpochDecls::mk(
            HashMap::from_obj(e8()),
            HashMap::from_obj(e8()),
            HashMap::from_obj(e8()),
<<<<<<< branch
        )
    };
    let init = PState::mk(
        HashMap::from_obj(e8()),
        LArray::from_vec((0..num_epochs).map(|_| empty_decls()).collect()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        HashMap::from_obj(e8()),
        LArray::from_vec(Vec::new()),
    );
    let (r, s) = StateLayer::run(init, g.reborrow(), |sl| {
        let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
        unsat_to_expr_proof_core(&mut pm, h)
    });
    mk_proof(g, r?, &s)
||||||| base
        );
        let (r, _) = StateLayer::run(init, g.reborrow(), |sl| {
            let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
            let m = &mut pm;
            let mut h = x(m)?;
            h = mk_ring_context(m, h)?;
            let ctxs = m.ctx().ctxs().clone();
            let history =
                PersistentArray::<Prod<Vars, VarMap>>::cast_ref(get(goal(m))?.vars_history())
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
                    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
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
}

/// `UnsatProof.toExprProof h`: the proof of `False` for the unsatisfiability witness `h`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.UnsatProof.toExprProof", boxed)]
pub fn unsat_proof_to_expr_proof_safe(g: &mut GoalM<'_>, h: UnsatProof) -> Res<Expr> {
    with_proof_context(g, |pm| unsat_to_expr_proof_core(pm, h))
=======
        );
        let (r, _) = StateLayer::run(init, g.reborrow(), |sl| {
            let mut pm = ReaderLayer::new(&pctx, sl.reborrow());
            let m = &mut pm;
            let mut h = x(m)?;
            h = mk_ring_context(m, h)?;
            let ctxs = m.ctx().ctxs().clone();
            let history =
                PersistentArray::<Prod<Vars, VarMap>>::cast_ref(get(goal(m))?.vars_history())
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
                    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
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
}

/// `UnsatProof.toExprProof h`: the proof of `False` for the unsatisfiability witness `h`.
pub fn unsat_proof_to_expr_proof_safe(g: &mut GoalM<'_>, h: UnsatProof) -> Res<Expr> {
    with_proof_context(g, |pm| unsat_to_expr_proof_core(pm, h))
>>>>>>> main
}

/// `setInconsistent h`: the conflict recorded while case splits are active, else the goal closed.
pub fn set_inconsistent_safe(g: &mut GoalM<'_>, h: UnsatProof) -> Res<()> {
    if get(g)?.case_splits() {
        super::util::modify(g, move |s| s.with_conflict_q(LOption::some(h)));
        Ok(())
    } else {
        let p = unsat_proof_to_expr_proof_safe(g, h)?;
        crate::grind::types_misc::close_goal(g, p)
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
    let zero = crate::data::vocab::expr3::mk_int_lit(&lean_obj::Int::from_i64(0));
    crate::sym::arith::to_expr::mk_context(m, ty, &zero, &v)
}

/// `getIntRingId?` (`Cutsat/CommRing.lean`): the commutative-ring id of `Int`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getIntRingId?", boxed, red_arg(x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_int_ring_id_q(g: &mut GoalM<'_>) -> Res<LOption<Nat>> {
    let int = crate::sym::sym_m::get_int_expr(crate::grind::handles::sym(g))?;
    crate::grind::arith::comm_ring::ring_id::get_comm_ring_id(g, int)
}

<<<<<<< branch
type DecVarSet =
    lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>;
type CollectState = lean_types::lean::meta::tactic::grind::arith::util::State;

fn collect_entry(
    s: CollectState,
    f: impl FnOnce(&mut crate::grind::arith::linear::proof::LeanDecVars),
) -> lean_obj::Obj {
    use lean_types::ProdApi;
    let mut st = crate::grind::arith::linear::proof::LeanDecVars(s);
    f(&mut st);
    lean_types::Prod::<lean_obj::Obj, CollectState>::new(lean_obj::Obj::boxed(0), st.0).into_obj()
}

/// `EqCnstr.collectDecVars`'s C entry signature (`CollectDecVarsM`: the decision variables read,
/// the state threaded).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.collectDecVars", boxed)]
pub fn entry_eq_collect_dec_vars(
    c: EqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::eq(&c, st))
}

/// `CooperSplit.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.CooperSplit.collectDecVars", boxed)]
pub fn entry_cooper_collect_dec_vars(
    c: CooperSplit,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::cooper(&c, st))
}

/// `DvdCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.collectDecVars", boxed)]
pub fn entry_dvd_collect_dec_vars(
    c: DvdCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::dvd(&c, st))
}

/// `LeCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.collectDecVars", boxed)]
pub fn entry_le_collect_dec_vars(
    c: LeCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::le(&c, st))
}

/// `DiseqCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.collectDecVars", boxed)]
pub fn entry_diseq_collect_dec_vars(
    c: DiseqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::diseq(&c, st))
}

/// `UnsatProof.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.UnsatProof.collectDecVars", boxed)]
pub fn entry_unsat_proof_collect_dec_vars(
    h: UnsatProof,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::unsat_into(&h, st))
}

/// `getRingContext` (private): the `CommRing` variable context of the current split depth.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.getRingContext", monad = CutsatProofM, boxed)]
pub fn entry_get_ring_context(m: &mut PM<'_>) -> Res<Expr> {
    get_ring_context(m)
}

||||||| base
type DecVarSet =
    lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>;
type CollectState = lean_types::lean::meta::tactic::grind::arith::util::State;

fn collect_entry(
    s: CollectState,
    f: impl FnOnce(&mut crate::grind::arith::linear::proof::LeanDecVars),
) -> lean_obj::Obj {
    use lean_types::ProdApi;
    let mut st = crate::grind::arith::linear::proof::LeanDecVars(s);
    f(&mut st);
    lean_types::Prod::<lean_obj::Obj, CollectState>::new(lean_obj::Obj::boxed(0), st.0).into_obj()
}

/// `EqCnstr.collectDecVars`'s C entry signature (`CollectDecVarsM`: the decision variables read,
/// the state threaded).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.collectDecVars", boxed)]
pub fn entry_eq_collect_dec_vars(
    c: EqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::eq(&c, st))
}

/// `CooperSplit.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.CooperSplit.collectDecVars", boxed)]
pub fn entry_cooper_collect_dec_vars(
    c: CooperSplit,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::cooper(&c, st))
}

/// `DvdCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.collectDecVars", boxed)]
pub fn entry_dvd_collect_dec_vars(
    c: DvdCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::dvd(&c, st))
}

/// `LeCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.LeCnstr.collectDecVars", boxed)]
pub fn entry_le_collect_dec_vars(
    c: LeCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::le(&c, st))
}

/// `DiseqCnstr.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.collectDecVars", boxed)]
pub fn entry_diseq_collect_dec_vars(
    c: DiseqCnstr,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::diseq(&c, st))
}

/// `UnsatProof.collectDecVars`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.UnsatProof.collectDecVars", boxed)]
pub fn entry_unsat_proof_collect_dec_vars(
    h: UnsatProof,
    _dec_vars: &DecVarSet,
    s: CollectState,
) -> lean_obj::Obj {
    collect_entry(s, |st| dec_vars::unsat_into(&h, st))
}

/// `getRingContext` (private): the ring context of the proof.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.getRingContext", monad = CutsatProofM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_get_ring_context(m: &mut PM<'_>) -> Res<Expr> {
    Ok(m.ctx().ring_ctx().clone())
}

=======
>>>>>>> main
/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "proof/derived.rs"]
pub mod derived;

/// `instInhabitedEpochDecls` (private; its `.default` is the derived instantiation's): no
/// declaration at any epoch.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.instInhabitedEpochDecls",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof"
)]
pub fn inst_inhabited_epoch_decls() -> EpochDecls {
    <EpochDecls as lean_types::derive::Inhabited>::default_value()
}
