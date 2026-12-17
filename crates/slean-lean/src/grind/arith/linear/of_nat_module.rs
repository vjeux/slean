//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/OfNatModule.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0), in part: `Nat` modules' records, and the
//! translation of their terms into the int-module envelope (`toQ`), with the congruence proofs.
//! `normNatModuleDiseq` with its `ReifyM`.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::linear_m::{get_prime, get_struct, modify_with, run};
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, meta, report_issue, sym, throw_error};
use crate::grind::meta_calls::is_def_eq_d;
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{NatStruct, State, Struct};
use lean_types::monad::{GoalM, OfNatModuleM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

name! {
    HADD = "HAdd.hAdd",
    HSMUL = "HSMul.hSMul",
    ZERO = "Zero.zero",
    OF_NAT = "OfNat.ofNat",
    ADD_CONGR = "Lean.Grind.IntModule.OfNatModule.add_congr",
    SMUL_CONGR = "Lean.Grind.IntModule.OfNatModule.smul_congr",
    TO_Q_ZERO = "Lean.Grind.IntModule.OfNatModule.toQ_zero",
}

/// `getNatStructId`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getNatStructId", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_nat_struct_id(m: &mut OfNatModuleM<'_>) -> Res<Nat> {
    Ok(m.ctx().nat_struct_id().clone())
}

/// `getNatStruct`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getNatStruct", boxed)]
pub fn get_nat_struct(m: &mut OfNatModuleM<'_>) -> Res<NatStruct> {
    let s = get_prime(m.inner_mut())?;
    let i = m.ctx().nat_struct_id().to_small().unwrap_or(usize::MAX);
    match s.nat_structs().get(i) {
        Some(ns) => Ok(ns.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid natStructId"),
        ),
    }
}

/// `OfNatModuleM.getStruct`: the int-module envelope's structure.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.OfNatModuleM.getStruct", boxed)]
pub fn get_struct_of_nat(m: &mut OfNatModuleM<'_>) -> Res<Struct> {
    let ns = get_nat_struct(m)?;
    run(m.inner_mut(), ns.struct_id().clone(), get_struct)
}

/// `modifyNatStruct f`.
pub fn modify_nat_struct_with(m: &mut OfNatModuleM<'_>, f: impl FnOnce(NatStruct) -> NatStruct) {
    let i = m.ctx().nat_struct_id().to_small().unwrap_or(usize::MAX);
    modify_with(m.inner_mut(), move |s: State| {
        let mut v: Vec<NatStruct> = s.nat_structs().iter().cloned().collect();
        let s = s.with_nat_structs(LArray::new());
        if i < v.len() {
            let cur = v[i].clone();
            v[i] = f(cur);
        }
        s.with_nat_structs(LArray::from_vec(v))
    });
}

/// `modifyNatStruct f` with a Lean closure.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.modifyNatStruct", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn modify_nat_struct(m: &mut OfNatModuleM<'_>, f: lean_obj::Obj) -> Res<()> {
    let f = lean_obj::closure::Closure::from_obj(f);
    modify_nat_struct_with(m, |s| NatStruct::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

/// `getTermNatStructId? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getTermNatStructId?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_nat_struct_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_nat_struct_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `inSameNatStruct? a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.inSameNatStruct?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn in_same_nat_struct_q(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<LOption<Nat>> {
    let Some(i1) = get_term_nat_struct_id_q(g, a)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let Some(i2) = get_term_nat_struct_id_q(g, b)?.get().cloned() else {
        return Ok(LOption::none());
    };
    if i1 != i2 {
        return Ok(LOption::none());
    }
    Ok(LOption::some(i1))
}

/// `setTermNatStructId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.setTermNatStructId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn set_term_nat_struct_id(m: &mut OfNatModuleM<'_>, e: Expr) -> Res<()> {
    let id = get_nat_struct_id(m)?;
    if let Some(id2) = get_term_nat_struct_id_q(m.inner_mut(), &e)?.get().cloned() {
        if id2 != id {
            report_issue(
                m.inner_mut(),
                m!(
                    "expression in two different nat module structures in linarith module",
                    indent_expr(&e)
                ),
            )?;
        }
        return Ok(());
    }
    modify_with(m.inner_mut(), move |s: State| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_nat_struct_id())
            .clone()
            .insert(ExprPtr::mk(e), id);
        s.with_expr_to_nat_struct_id(map.into_obj())
    });
    Ok(())
}

fn term_map(ns: &NatStruct) -> &PersistentHashMap<ExprPtr, Prod<Expr, Expr>> {
    PersistentHashMap::cast_ref(ns.term_map())
}

fn insert_term(m: &mut OfNatModuleM<'_>, e: Expr, r: Prod<Expr, Expr>) {
    modify_nat_struct_with(m, move |ns: NatStruct| {
        let tm = term_map(&ns).clone().insert(ExprPtr::mk(e), r);
        ns.with_term_map(tm.into_obj())
    });
}

/// `mkOfNatModuleVar e` (private): `toQ e`, internalized, with `rfl`.
fn mk_of_nat_module_var(m: &mut OfNatModuleM<'_>, e: Expr) -> Res<(Expr, Expr)> {
    if let Some(r) = term_map(&get_nat_struct(m)?).find(&ExprPtr::mk(e.clone())) {
        return Ok((r.fst().clone(), r.snd().clone()));
    }
    let s = get_nat_struct(m)?;
    let to_qe = crate::sym::sym_m::share_common(
        sym(m.inner_mut()),
        Expr::app(s.to_q_fn().clone(), e.clone()),
    )?;
    let generation = crate::grind::goal_types::get_generation(m.inner_mut(), &e)?;
    crate::grind::internalize::internalize_impl(
        m.inner_mut(),
        to_qe.clone(),
        generation,
        LOption::none(),
    )?;
    let h = Expr::app(s.rfl_q().clone(), to_qe.clone());
    insert_term(m, e.clone(), Prod::new(to_qe.clone(), h.clone()));
    set_term_nat_struct_id(m, e.clone())?;
    crate::grind::solver_ext::entry_mark_term(
        m.inner_mut(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT
                .get()
                .clone(),
        )),
        e,
    )?;
    Ok((to_qe, h))
}

/// `mkOfNatModuleVar`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.OfNatModule.0.Lean.Meta.Grind.Arith.Linear.mkOfNatModuleVar",
    boxed
)]
pub fn entry_mk_of_nat_module_var(m: &mut OfNatModuleM<'_>, e: Expr) -> Res<Prod<Expr, Expr>> {
    let (a, b) = mk_of_nat_module_var(m, e)?;
    Ok(Prod::new(a, b))
}

fn same_arg(f: &Expr, inst: &Expr) -> bool {
    match f.view() {
        ExprView::App { arg, .. } => arg.ptr_eq(inst),
        _ => false,
    }
}

/// `isAddInst natStruct inst` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.OfNatModule.0.Lean.Meta.Grind.Arith.Linear.isAddInst",
    boxed
)]
pub fn is_add_inst(ns: &NatStruct, inst: &Expr) -> bool {
    same_arg(ns.add_fn(), inst)
}

/// `isZeroInst natStruct inst` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.OfNatModule.0.Lean.Meta.Grind.Arith.Linear.isZeroInst",
    boxed
)]
pub fn is_zero_inst(ns: &NatStruct, inst: &Expr) -> bool {
    same_arg(ns.zero(), inst)
}

/// `isSMulInst natStruct inst` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.OfNatModule.0.Lean.Meta.Grind.Arith.Linear.isSMulInst",
    boxed
)]
pub fn is_smul_inst(ns: &NatStruct, inst: &Expr) -> bool {
    same_arg(ns.smul_fn(), inst)
}

fn mk_const(n: &lean_types::init::prelude::Name, ns: &NatStruct) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(vec![ns.u().clone()]))
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `ofNatModule' e` (private): `e`'s image in the envelope and the proof `toQ e = e'`.
fn of_nat_module_prime(m: &mut OfNatModuleM<'_>, e: Expr) -> Res<(Expr, Expr)> {
    let s = get_struct_of_nat(m)?;
    let ns = get_nat_struct(m)?;
    let (head, args) = spine(&e);
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        if !is_add_inst(&ns, i) {
            return mk_of_nat_module_var(m, e);
        }
        let (a, b) = (a.clone(), b.clone());
        let (a2, ha) = of_nat_module_prime(m, a.clone())?;
        let (b2, hb) = of_nat_module_prime(m, b.clone())?;
        let e2 = apps(s.add_fn().clone(), [a2.clone(), b2.clone()]);
        let h = apps(
            mk_const(ADD_CONGR.get(), &ns),
            [
                ns.r#type().clone(),
                ns.nat_module_inst().clone(),
                a,
                b,
                a2,
                b2,
                ha,
                hb,
            ],
        );
        return Ok((e2, h));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSMUL.get(), 6) {
        if !is_smul_inst(&ns, i) {
            return mk_of_nat_module_var(m, e);
        }
        let (a, b) = (a.clone(), b.clone());
        let (b2, hb) = of_nat_module_prime(m, b.clone())?;
        let e2 = apps(s.nsmul_fn().clone(), [a.clone(), b2.clone()]);
        let h = apps(
            mk_const(SMUL_CONGR.get(), &ns),
            [
                ns.r#type().clone(),
                ns.nat_module_inst().clone(),
                a,
                b,
                b2,
                hb,
            ],
        );
        return Ok((e2, h));
    }
    let zero_case = |ns: &NatStruct| {
        let h = apps(
            mk_const(TO_Q_ZERO.get(), ns),
            [ns.r#type().clone(), ns.nat_module_inst().clone()],
        );
        (s.zero().clone(), h)
    };
    if let Some([_, i]) = app_of(&head, &args, ZERO.get(), 2) {
        if is_zero_inst(&ns, i) {
            return Ok(zero_case(&ns));
        }
        return mk_of_nat_module_var(m, e);
    }
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        if is_def_eq_d(meta(m.inner_mut()), e.clone(), ns.zero().clone())? {
            return Ok(zero_case(&ns));
        }
        return mk_of_nat_module_var(m, e);
    }
    mk_of_nat_module_var(m, e)
}

/// `ofNatModule' e`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.OfNatModule.0.Lean.Meta.Grind.Arith.Linear.ofNatModule'",
    boxed
)]
pub fn entry_of_nat_module_prime(m: &mut OfNatModuleM<'_>, e: Expr) -> Res<Prod<Expr, Expr>> {
    let (a, b) = of_nat_module_prime(m, e)?;
    Ok(Prod::new(a, b))
}

/// `ofNatModule e`: `e`'s preprocessed image in the envelope (internalized under the int-module
/// virtual parent) and the proof `toQ e = e'`, cached.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.ofNatModule", boxed)]
pub fn of_nat_module(m: &mut OfNatModuleM<'_>, e: Expr) -> Res<Prod<Expr, Expr>> {
    if let Some(r) = term_map(&get_nat_struct(m)?).find(&ExprPtr::mk(e.clone())) {
        return Ok(r.clone());
    }
    let (e2, h) = of_nat_module_prime(m, e.clone())?;
    let r = crate::grind::simp::preprocess_impl(m.inner_mut(), e2)?;
    let (e2, h) = match r.proof_q().get() {
        Some(proof) => {
            let proof = proof.clone();
            (
                r.expr().clone(),
                crate::meta::app_builder::exports::mk_eq_trans(meta(m.inner_mut()), h, proof)?,
            )
        }
        None => (r.expr().clone(), h),
    };
    let generation = crate::grind::goal_types::get_generation(m.inner_mut(), &e)?;
    crate::grind::internalize::internalize_impl(
        m.inner_mut(),
        e2.clone(),
        generation,
        LOption::some(crate::grind::arith::util::get_int_module_virtual_parent()),
    )?;
    set_term_nat_struct_id(m, e.clone())?;
    insert_term(m, e, Prod::new(e2.clone(), h.clone()));
    Ok(Prod::new(e2, h))
}

/// `OfNatModuleM.run natStructId x`: `x` with the `Nat`-module structure id.
pub fn of_nat_module_m_run<R>(
    g: &mut GoalM<'_>,
    nat_struct_id: Nat,
    x: impl FnOnce(&mut OfNatModuleM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::{
        Context, ContextApi,
    };
    let ctx = Context::mk(nat_struct_id);
    let mut m = OfNatModuleM::new(&ctx, lean_obj::monad::MonadHandle::reborrow(g));
    x(&mut m)
}

/// `OfNatModuleM.run`'s C entry signature (`x` a Lean `OfNatModuleM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.OfNatModuleM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_of_nat_module_m_run(
    g: &mut GoalM<'_>,
    nat_struct_id: Nat,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    of_nat_module_m_run(g, nat_struct_id, |m| {
        lean_obj::closure::Closure::cast_ref(&x)
            .call(m, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

// ---------------------------------------------------------------------------------------------
// `normNatModuleDiseq` and its `ReifyM` (a `StateRefT` over `OfNatModuleM` holding the variables
// met so far, keyed by pointer as `ExprPtr` is).
// ---------------------------------------------------------------------------------------------

name! {
    EQ_NORM_N = "Lean.Grind.Linarith.eq_normN",
}

#[derive(Default)]
struct ReifyState {
    var_map: std::collections::HashMap<usize, Nat>,
    vars: Vec<Expr>,
}

type LinExpr = lean_types::init::grind::ordered::linarith::Expr;

/// `reifyVar e` (private).
fn reify_var(st: &mut ReifyState, e: &Expr) -> LinExpr {
    use lean_types::init::grind::ordered::linarith::ExprApi;
    if let Some(x) = st.var_map.get(&e.as_obj().addr()) {
        return LinExpr::var(x.clone());
    }
    let x = Nat::from_u64(st.vars.len() as u64);
    st.vars.push(e.clone());
    st.var_map.insert(e.as_obj().addr(), x.clone());
    LinExpr::var(x)
}

/// `reify e` (private): `e` as a linear expression over the `Nat` module's operations.
fn reify(m: &mut OfNatModuleM<'_>, st: &mut ReifyState, e: &Expr) -> Res<LinExpr> {
    use lean_types::init::grind::ordered::linarith::ExprApi;
    let ns = get_nat_struct(m)?;
    let (head, args) = spine(e);
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        if !is_add_inst(&ns, i) {
            return Ok(reify_var(st, e));
        }
        let (a, b) = (a.clone(), b.clone());
        let ra = reify(m, st, &a)?;
        let rb = reify(m, st, &b)?;
        return Ok(LinExpr::add(ra, rb));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSMUL.get(), 6) {
        if !is_smul_inst(&ns, i) {
            return Ok(reify_var(st, e));
        }
        let (a, b) = (a.clone(), b.clone());
        let Some(k) = crate::meta::lit_values::exports::get_nat_value_q(meta(m.inner_mut()), &a)?
            .get()
            .cloned()
        else {
            return Ok(reify_var(st, e));
        };
        let rb = reify(m, st, &b)?;
        return Ok(LinExpr::nat_mul(k, rb));
    }
    if let Some([_, i]) = app_of(&head, &args, ZERO.get(), 2) {
        if is_zero_inst(&ns, i) {
            return Ok(LinExpr::zero());
        }
        return Ok(reify_var(st, e));
    }
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        if is_def_eq_d(meta(m.inner_mut()), e.clone(), ns.zero().clone())? {
            return Ok(LinExpr::zero());
        }
        return Ok(reify_var(st, e));
    }
    Ok(reify_var(st, e))
}

/// `normNatModuleDiseq a b` (`OfNatModule.lean`): a disequality `a ≠ b` in a `Nat` module whose
/// sides normalize (`toPolyN`) to the same polynomial closes the goal with `eq_normN`.
pub fn norm_nat_module_diseq(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    let mut st = ReifyState::default();
    let ea = reify(m, &mut st, &a)?;
    let eb = reify(m, &mut st, &b)?;
    let pa = slean_init::tactics::init::grind::module::nat_module_norm::to_poly_n(ea.clone());
    let pb = slean_init::tactics::init::grind::module::nat_module_norm::to_poly_n(eb.clone());
    if !::lean_types::init::grind::ordered::linarith::lean_grind_linarith_inst_beq_poly_beq::<
        crate::data::derive_rt::Rt,
    >(&pa, &pb)
    {
        return Ok(());
    }
    let ns = get_nat_struct(m)?;
    let ctx = crate::sym::arith::to_expr::mk_context(
        meta(m.inner_mut()),
        ns.r#type(),
        ns.zero(),
        &st.vars,
    )?;
    let heq = apps(
        mk_const(EQ_NORM_N.get(), &ns),
        [
            ns.r#type().clone(),
            ns.nat_module_inst().clone(),
            ctx,
            super::to_expr::of_lin_expr(ea),
            super::to_expr::of_lin_expr(eb),
            Expr::cast_ref(lean_glue::globals::EAGER_REFL_BOOL_TRUE.get()).clone(),
        ],
    );
    let g = m.inner_mut();
    let dp = crate::grind::diseq::mk_diseq_proof(g, a, b)?;
    crate::grind::types_misc::close_goal(g, Expr::app(dp, heq))
}

/// `normNatModuleDiseq`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.normNatModuleDiseq", boxed)]
pub fn entry_norm_nat_module_diseq(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    norm_nat_module_diseq(m, a, b)
}
