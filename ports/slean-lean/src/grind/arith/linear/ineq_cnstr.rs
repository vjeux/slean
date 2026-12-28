//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/IneqCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): asserting linarith inequalities (stored as
//! lower/upper bounds of their leading variable), and the propagation of decided `≤`/`<` atoms
//! from ordered commutative rings, int modules and `Nat` modules.

use super::den;
use super::known::{Given, Ineq, Unsat};
use super::linear_m::{
    get_struct, is_linear_order, is_ordered_comm_ring, modify_struct_with, run, say_cnstr,
    update_occs, with_ring_m,
};
use super::reify::reify_q;
use super::ring_poly::RingPoly;
use super::store;
use super::var::{denote_ineq, to_int_module_expr};
use crate::grind::handles::{Res, charge, config};
use crate::meta_match::util::get_app_args as app_args;
use lean_obj::monad::MonadHandle;
use lean_obj::{Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::grind::ordered::linarith::Expr as LinExpr;
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::Context as NatContext;
use lean_types::lean::meta::tactic::grind::arith::linear::types::Struct;
use lean_types::monad::{GoalM, LinearM, OfNatModuleM};
use lean_types::prelude::*;
use slean_base::linarith::Poly;
use slean_base::rational::Rational;
use slean_init::tactics::init::grind::ordered::linarith::block_of;
use slean_meta_arena::grind::linear::beats;
use slean_meta_arena::grind::linear::cnstr::{IneqCnstr, IneqWhy, RingIneqCnstr, RingWhy};
use slean_meta_arena::grind::shared::shared;
use slean_rt::containers::PersistentArrayExt;

names! {
    CLS_ASSERT = "grind.linarith.assert";
    CLS_UNSAT = "grind.linarith.unsat";
    CLS_TRIVIAL = "grind.linarith.trivial";
    CLS_STORE = "grind.linarith.assert.store";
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

/// `c.assert`: a constant constraint is trivial or a conflict; otherwise it bounds its leading variable (below when its coefficient is
/// negative), resetting the assignment from that variable when it is violated.
pub(super) fn assert(m: &mut LinearM<'_>, c: Ineq) -> Res<()> {
    say_cnstr(m, CLS_ASSERT.get(), &c, denote_ineq)?;
    let Some((a, x, _)) = c.p.split() else {
        if !c.strict {
            return say_cnstr(m, CLS_TRIVIAL.get(), &c, denote_ineq);
        }
        say_cnstr(m, CLS_UNSAT.get(), &c, denote_ineq)?;
        return super::proof::set_inconsistent(m, Unsat::Lt(c));
    };
    let (lower, x) = (a.is_below_zero(), x.clone());
    say_cnstr(m, CLS_STORE.get(), &c, denote_ineq)?;
    update_occs(m, &c.p)?;
    charge(beats::INEQ + beats::eval(c.p.len()));
    store::change(m, |all| {
        let value = all.eval(&c.p);
        let is_violated = |v: Rational| {
            if c.strict {
                v >= Rational::ZERO
            } else {
                v > Rational::ZERO
            }
        };
        if value.is_some_and(is_violated) {
            all.values.keep(&x);
        }
        all.bounds_mut(lower).push(&x, c);
    })
}

/// `CommRing.reify? e (skipVar := false)` in the structure's ring.
pub(super) fn ring_reify(m: &mut LinearM<'_>, e: Expr) -> Res<Option<RingExpr>> {
    with_ring_m(m, |r| {
        let e = crate::grind::arith::comm_ring::reify::reify_q(r, e, false, Nat::small(0))?;
        Ok(e.get().cloned())
    })
}

/// `(lhs.sub rhs).norm`
pub(super) fn difference(lhs: &LinExpr, rhs: &LinExpr) -> Poly {
    norm(&LinExpr::sub(lhs.clone(), rhs.clone()))
}

/// `e.norm`
pub(super) fn norm(e: &LinExpr) -> Poly {
    let p = block_of(e).norm();
    charge(beats::norm(p.len()));
    p
}

/// `reify? e (skipVar := false) generation`
pub(super) fn reify(m: &mut LinearM<'_>, e: Expr, generation: Nat) -> Res<Option<LinExpr>> {
    Ok(reify_q(m, e, false, generation)?.get().cloned())
}

/// `reify? e (skipVar := false) (← getGeneration of)`
pub(super) fn reify_at(m: &mut LinearM<'_>, e: Expr, of: &Expr) -> Res<Option<LinExpr>> {
    let generation = crate::grind::goal_types::get_generation(m.inner_mut(), of)?;
    reify(m, e, generation)
}

/// `modifyStruct fun s => { s with ignored := s.ignored.push e }`
pub(super) fn ignore(m: &mut LinearM<'_>, e: Expr) {
    modify_struct_with(m, |s: Struct| {
        let ignored = PersistentArray::<Expr>::cast_ref(s.ignored()).clone();
        let s = s.with_ignored(lean_obj::Obj::boxed(0));
        s.with_ignored(ignored.push(e).into_obj())
    });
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
    if !eq_true && !is_linear_order(m)? {
        ignore(m, e);
        return Ok(());
    }
    let (p, strict) = match eq_true {
        true => (RingPoly::difference(&lhs, &rhs), strict),
        false => (RingPoly::difference(&rhs, &lhs), !strict),
    };
    let not = !eq_true;
    let why = RingWhy::Given(Given::RingOne { e, lhs, rhs, not });
    let c = den::ineq(m, shared(RingIneqCnstr { p, strict, why }))?;
    let lhs = to_int_module_expr(m, &c.p, generation.clone())?;
    let Some(lhs) = reify(m, lhs, generation)? else {
        return Ok(());
    };
    let p = norm(&lhs);
    let why = IneqWhy::Ring(c, Given::Lhs(lhs));
    assert(m, shared(IneqCnstr { p, strict, why }))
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
    let Some(lhs) = reify_at(m, lhs.clone(), &lhs)? else {
        return Ok(());
    };
    let Some(rhs) = reify_at(m, rhs.clone(), &rhs)? else {
        return Ok(());
    };
    if !eq_true && !is_linear_order(m)? {
        ignore(m, e);
        return Ok(());
    }
    let c = match eq_true {
        true => IneqCnstr {
            p: difference(&lhs, &rhs),
            strict,
            why: IneqWhy::Given(Given::Core { e, lhs, rhs }),
        },
        false => IneqCnstr {
            p: difference(&rhs, &lhs),
            strict: !strict,
            why: IneqWhy::Given(Given::NotCore { e, lhs, rhs }),
        },
    };
    assert(m, shared(c))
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
    in_envelope(m, lhs, rhs, |m, id, lhs, rhs| {
        let c = match eq_true {
            true => IneqCnstr {
                p: difference(&lhs, &rhs),
                strict,
                why: IneqWhy::Given(Given::CoreOfNat { e, id, lhs, rhs }),
            },
            false => IneqCnstr {
                p: difference(&rhs, &lhs),
                strict: !strict,
                why: IneqWhy::Given(Given::NotCoreOfNat { e, id, lhs, rhs }),
            },
        };
        assert(m, shared(c))
    })
}

/// `f` in the structure that is the envelope of `m`'s module, with the module's number and what `a` and `b` are read as there, if both are.
pub(super) fn in_envelope(
    m: &mut OfNatModuleM<'_>,
    a: Expr,
    b: Expr,
    f: impl FnOnce(&mut LinearM<'_>, Nat, LinExpr, LinExpr) -> Res<()>,
) -> Res<()> {
    let ns = super::of_nat_module::get_nat_struct(m)?;
    let of = |m: &mut _, e: &Expr| super::of_nat_module::of_nat_module(m, e.clone());
    let (a2, b2) = (of(m, &a)?.fst().clone(), of(m, &b)?.fst().clone());
    run(m.inner_mut(), ns.struct_id().clone(), |m| {
        let Some(a) = reify_at(m, a2, &a)? else {
            return Ok(());
        };
        let Some(b) = reify_at(m, b2, &b)? else {
            return Ok(());
        };
        f(m, ns.id().clone(), a, b)
    })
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
