//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/IneqCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): asserting linarith inequalities (stored as
//! lower/upper bounds of their leading variable), and the propagation of decided `≤`/`<` atoms
//! from ordered commutative rings, int modules and `Nat` modules.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::linear_m::{
    get_struct, has_lawful_lt, ineq_cnstr_satisfied, is_linear_order, is_ordered_comm_ring,
    modify_struct_with, poly_update_occs, reset_assignment_from, run,
};
use super::var::ineq_cnstr_denote_expr;
use super::var::poly_to_int_module_expr as to_int_module_expr;
use crate::grind::handles::{Res, config, trace};
use crate::name;
use lean_containers::PersistentArrayExt;
use lean_obj::monad::MonadHandle;
use lean_obj::{Int, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::grind::ordered::linarith::{Expr as LinExpr, PolyView};
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::Context as NatContext;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    IneqCnstr, IneqCnstrProof, RingIneqCnstr, RingIneqCnstrProof, Struct, UnsatProof,
};
use lean_types::monad::{GoalM, LinearM, OfNatModuleM, RingM};
use lean_types::prelude::*;
use slean_init::tactics::init::grind::ordered::linarith::expr_norm;
use slean_init::tactics::init::grind::ring::comm_solver::to_poly;

name! {
    CLS_ASSERT = "grind.linarith.assert",
    CLS_UNSAT = "grind.linarith.unsat",
    CLS_TRIVIAL = "grind.linarith.trivial",
    CLS_STORE = "grind.linarith.assert.store",
}

/// `isInstOf fn? inst` (private): `fn?`'s instance argument is `inst`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr.0.Lean.Meta.Grind.Arith.Linear.isInstOf",
    boxed
)]
pub fn is_inst_of(f: &LOption<Expr>, inst: &Expr) -> bool {
    match f.get() {
        Some(f) => match f.view() {
            ExprView::App { arg, .. } => arg.ptr_eq(inst),
            _ => false,
        },
        None => false,
    }
}

/// `trace[cls] "{← c.denoteExpr}"`.
fn trace_cnstr(m: &mut LinearM<'_>, cls: &Name, c: &IneqCnstr) -> Res<()> {
    if !crate::grind::handles::is_tracing_enabled(m.inner_mut(), cls) {
        return Ok(());
    }
    let e = ineq_cnstr_denote_expr(m, c)?;
    trace(m.inner_mut(), cls, |_| Ok(crate::m!(e)))
}

/// `IneqCnstr.assert c`: a constant constraint is trivial or a conflict; otherwise it bounds its
/// leading variable (below when its coefficient is negative), resetting the assignment from that
/// variable when it is violated.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.assert", boxed)]
pub fn ineq_cnstr_assert(m: &mut LinearM<'_>, c: IneqCnstr) -> Res<()> {
    trace_cnstr(m, CLS_ASSERT.get(), &c)?;
    let PolyView::Add { k: a, v: x, .. } = c.p().view() else {
        if c.strict() {
            trace_cnstr(m, CLS_UNSAT.get(), &c)?;
            crate::grind::arith::linear::proof::set_inconsistent(m, UnsatProof::lt(c))?;
        } else {
            trace_cnstr(m, CLS_TRIVIAL.get(), &c)?;
        }
        return Ok(());
    };
    let (a, x) = (a.clone(), x.clone());
    trace_cnstr(m, CLS_STORE.get(), &c)?;
    poly_update_occs(m, c.p())?;
    let (x2, c2) = (x.clone(), c.clone());
    let lower = a < Int::from_i64(0);
    modify_struct_with(m, move |s: Struct| {
        let push = |arr: &lean_obj::Obj| {
            let a = PersistentArray::<PersistentArray<IneqCnstr>>::cast_ref(arr).clone();
            match x2.to_small().and_then(|i| a.get(i).cloned()) {
                Some(cs) => crate::data::data::persistent_array::set(a, &x2, cs.push(c2.clone())),
                None => a,
            }
        };
        if lower {
            let l = push(s.lowers());
            s.with_lowers(l.into_obj())
        } else {
            let u = push(s.uppers());
            s.with_uppers(u.into_obj())
        }
    });
    if ineq_cnstr_satisfied(m, &c)? == LBool::False {
        reset_assignment_from(m, &x)?;
    }
    Ok(())
}

/// `withRingM (reify? e (skipVar := false))`.
fn ring_reify(m: &mut LinearM<'_>, e: Expr) -> Res<Option<RingExpr>> {
    let s = get_struct(m)?;
    let Some(ring_id) = s.ring_id_q().get().cloned() else {
        return crate::grind::arith::linear::linear_m::entry_throw_not_comm_ring(m).map(|_| None);
    };
    let ctx = RingContext::mk(ring_id, false);
    let mut r = RingM::new(&ctx, m.inner_mut().reborrow());
    Ok(
        crate::grind::arith::comm_ring::reify::reify_q(&mut r, e, false)?
            .get()
            .cloned(),
    )
}

fn ignore(m: &mut LinearM<'_>, e: Expr) {
    modify_struct_with(m, move |s: Struct| {
        let ig = PersistentArray::<Expr>::cast_ref(s.ignored())
            .clone()
            .push(e);
        s.with_ignored(ig.into_obj())
    });
}

fn linear_reify(m: &mut LinearM<'_>, e: Expr, skip_var: bool) -> Res<Option<LinExpr>> {
    Ok(crate::grind::arith::linear::reify::reify_q(m, e, skip_var)?
        .get()
        .cloned())
}

/// The normalized ring constraint `p ≤ 0` (or `< 0`), back as an int-module constraint.
fn assert_ring_cnstr(
    m: &mut LinearM<'_>,
    c: RingIneqCnstr,
    strict: bool,
    generation: Nat,
) -> Res<()> {
    let c = crate::grind::arith::linear::den::ring_ineq_cnstr_cleanup_denominators(m, c)?;
    let lhs = to_int_module_expr(m, c.p().clone(), generation)?;
    let Some(lhs) = crate::grind::arith::linear::reify::reify_q(m, lhs, false)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let p = expr_norm(lhs.clone());
    ineq_cnstr_assert(m, IneqCnstr::mk(p, strict, IneqCnstrProof::ring(c, lhs)))
}

/// `propagateCommRingIneq e lhs rhs strict eqTrue`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr.0.Lean.Meta.Grind.Arith.Linear.propagateCommRingIneq",
    boxed
)]
pub fn propagate_comm_ring_ineq(
    m: &mut LinearM<'_>,
    e: Expr,
    lhs: Expr,
    rhs: Expr,
    strict: bool,
    eq_true: bool,
) -> Res<()> {
    let Some(lhs) = ring_reify(m, lhs)? else {
        return Ok(());
    };
    let Some(rhs) = ring_reify(m, rhs)? else {
        return Ok(());
    };
    let generation = crate::grind::goal_types::get_generation(m.inner_mut(), &e)?;
    if eq_true {
        let p = to_poly(RingExpr::sub(lhs.clone(), rhs.clone()));
        let c = RingIneqCnstr::mk(p, strict, RingIneqCnstrProof::core(e, lhs, rhs));
        return assert_ring_cnstr(m, c, strict, generation);
    }
    if is_linear_order(m)? && has_lawful_lt(m)? {
        let p = to_poly(RingExpr::sub(rhs.clone(), lhs.clone()));
        let strict = !strict;
        let c = RingIneqCnstr::mk(p, strict, RingIneqCnstrProof::not_core(e, lhs, rhs));
        return assert_ring_cnstr(m, c, strict, generation);
    }
    ignore(m, e);
    Ok(())
}

/// `propagateIntModuleIneq e lhs rhs strict eqTrue`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr.0.Lean.Meta.Grind.Arith.Linear.propagateIntModuleIneq",
    boxed
)]
pub fn propagate_int_module_ineq(
    m: &mut LinearM<'_>,
    e: Expr,
    lhs: Expr,
    rhs: Expr,
    strict: bool,
    eq_true: bool,
) -> Res<()> {
    let Some(lhs) = crate::grind::arith::linear::reify::reify_q(m, lhs, false)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let Some(rhs) = crate::grind::arith::linear::reify::reify_q(m, rhs, false)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    if eq_true {
        let p = expr_norm(LinExpr::sub(lhs.clone(), rhs.clone()));
        return ineq_cnstr_assert(
            m,
            IneqCnstr::mk(p, strict, IneqCnstrProof::core(e, lhs, rhs)),
        );
    }
    if is_linear_order(m)? && has_lawful_lt(m)? {
        let p = expr_norm(LinExpr::sub(rhs.clone(), lhs.clone()));
        return ineq_cnstr_assert(
            m,
            IneqCnstr::mk(p, !strict, IneqCnstrProof::not_core(e, lhs, rhs)),
        );
    }
    ignore(m, e);
    Ok(())
}

/// `propagateNatModuleIneq e lhs rhs strict eqTrue`: through the `Nat` module's int-module
/// envelope.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr.0.Lean.Meta.Grind.Arith.Linear.propagateNatModuleIneq",
    boxed
)]
pub fn propagate_nat_module_ineq(
    m: &mut OfNatModuleM<'_>,
    e: Expr,
    lhs: Expr,
    rhs: Expr,
    strict: bool,
    eq_true: bool,
) -> Res<()> {
    let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(m)?;
    let lhs1 = crate::grind::arith::linear::of_nat_module::of_nat_module(m, lhs)?
        .fst()
        .clone();
    let rhs1 = crate::grind::arith::linear::of_nat_module::of_nat_module(m, rhs)?
        .fst()
        .clone();
    let (sid, nid) = (ns.struct_id().clone(), ns.id().clone());
    run(m.inner_mut(), sid, |m| {
        let Some(lhs2) = crate::grind::arith::linear::reify::reify_q(m, lhs1, false)?
            .get()
            .cloned()
        else {
            return Ok(());
        };
        let Some(rhs2) = crate::grind::arith::linear::reify::reify_q(m, rhs1, false)?
            .get()
            .cloned()
        else {
            return Ok(());
        };
        if eq_true {
            let p = expr_norm(LinExpr::sub(lhs2.clone(), rhs2.clone()));
            return ineq_cnstr_assert(
                m,
                IneqCnstr::mk(p, strict, IneqCnstrProof::core_of_nat(e, nid, lhs2, rhs2)),
            );
        }
        let p = expr_norm(LinExpr::sub(rhs2.clone(), lhs2.clone()));
        ineq_cnstr_assert(
            m,
            IneqCnstr::mk(
                p,
                !strict,
                IneqCnstrProof::not_core_of_nat(e, nid, lhs2, rhs2),
            ),
        )
    })
}

fn app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

/// `propagateIneq e eqTrue`: a decided `α`-inequality asserted in `α`'s structure (ordered
/// commutative ring or int module) or `Nat` module.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.propagateIneq", boxed)]
pub fn propagate_ineq(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    if !config(g).linarith() {
        return Ok(());
    }
    let args = app_args(&e);
    let [alpha, inst, lhs, rhs] = args.as_slice() else {
        return Ok(());
    };
    let (alpha, inst, lhs, rhs) = (alpha.clone(), inst.clone(), lhs.clone(), rhs.clone());
    if let Some(struct_id) =
        crate::grind::arith::linear::struct_id::get_struct_id_q(g, alpha.clone())?
            .get()
            .cloned()
    {
        return run(g, struct_id, |m| {
            let s = get_struct(m)?;
            let strict = if is_inst_of(s.le_fn_q(), &inst) {
                false
            } else if is_inst_of(s.lt_fn_q(), &inst) {
                true
            } else {
                return Ok(());
            };
            // v4.37: also ignored without an ordered additive structure.
            let no_order_add = false;
            if no_order_add || (strict && s.lawful_order_lt_inst_q().get().is_none()) {
                ignore(m, e.clone());
                return Ok(());
            }
            if is_ordered_comm_ring(m)? {
                propagate_comm_ring_ineq(m, e.clone(), lhs.clone(), rhs.clone(), strict, eq_true)
            } else {
                propagate_int_module_ineq(m, e.clone(), lhs.clone(), rhs.clone(), strict, eq_true)
            }
        });
    }
    let Some(nat_struct_id) =
        crate::grind::arith::linear::struct_id::get_nat_struct_id_q(g, alpha)?
            .get()
            .cloned()
    else {
        return Ok(());
    };
    let ctx = NatContext::mk(nat_struct_id);
    let mut m = OfNatModuleM::new(&ctx, g.reborrow());
    let s = crate::grind::arith::linear::of_nat_module::get_nat_struct(&mut m)?;
    if s.le_inst_q().get().is_none()
        || s.is_preorder_inst_q().get().is_none()
        || s.ordered_add_inst_q().get().is_none()
    {
        return Ok(());
    }
    let eqv = |a: &Expr| lean_glue::instances::lean_expr_eqv(a.obj(), inst.obj());
    let strict = if s.le_inst_q().get().is_some_and(eqv) {
        false
    } else if s.lt_inst_q().get().is_some_and(eqv) {
        true
    } else {
        return Ok(());
    };
    if strict && s.lawful_order_lt_inst_q().get().is_none() {
        return Ok(());
    }
    if !eq_true && s.is_linear_inst_q().get().is_none() {
        return Ok(());
    }
    propagate_nat_module_ineq(&mut m, e, lhs, rhs, strict, eq_true)
}
