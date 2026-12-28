//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Types.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the order of the ring solver's equations, the
//! polynomial of a derivation, the `Inhabited` instances of its records, and `modify'`. The
//! structures and `ringExt` stay Lean's; their Rust forms here serve the ports (`get'` is
//! ring_m's `get_prime`).
//!
//! `RingM.run`, `SemiringM.run`, `NonCommRingM.run`, `NonCommSemiringM.run` and
//! `withCheckCoeffDvd` (abbreviations of RingM.lean, SemiringM.lean, NonCommRingM.lean and
//! NonCommSemiringM.lean) are written here at their monads.
//!
//! Safe code over lean-types handles; entries from export!.

use super::ring_m::modify_with;
use crate::grind::handles::Res;
use lean_obj::monad::{MonadHandle, ReaderLayer};
use lean_obj::{Nat, Value};
use lean_types::init::grind::ring::comm_solver::{Poly, PolyView};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::non_comm_ring_m::{
    Context as NonCommRingContext, ContextApi as _,
};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::non_comm_semiring_m::{
    Context as NonCommSemiringContext, ContextApi as _,
};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::semiring_m::{
    Context as SemiringContext, ContextApi as _,
};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    EqCnstr, PolyDerivation, PolyDerivationView,
};

use lean_types::monad::{GoalM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use slean_base::number::Natural;
use slean_init::tactics::init::grind::ring::comm_solver::powers_of;
use std::cmp::Ordering;

/// `p.degree`: of its first monomial.
fn degree(p: &Poly) -> Natural {
    match p.view() {
        PolyView::Num { .. } => Natural::ZERO,
        PolyView::Add { v, .. } => powers_of(v).degree(),
    }
}

/// `EqCnstr.compare c₁ c₂`: by sugar, then by the polynomial's degree, then by id.
pub fn eq_cnstr_compare(c1: &EqCnstr, c2: &EqCnstr) -> Ordering {
    c1.sugar()
        .cmp(c2.sugar())
        .then_with(|| degree(c1.p()).cmp(&degree(c2.p())))
        .then_with(|| c1.id().cmp(c2.id()))
}

/// The export of `EqCnstr.compare` (`Ordering` as its constructor index).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.compare", boxed, ret_repr = u8)]
pub fn entry_eq_cnstr_compare(c1: &EqCnstr, c2: &EqCnstr) -> u8 {
    match eq_cnstr_compare(c1, c2) {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// `PolyDerivation.p d`: the polynomial the derivation ends with.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.PolyDerivation.p", boxed)]
pub fn poly_derivation_p(d: &PolyDerivation) -> Poly {
    match d.view() {
        PolyDerivationView::Input { p } => p.clone(),
        PolyDerivationView::Step { p, .. } => p.clone(),
        PolyDerivationView::NormEq0 { p, .. } => p.clone(),
        _ => unreachable!(),
    }
}

/// `RingM.run ringId x` (RingM.lean): `x` with the ring id, `checkCoeffDvd := false`.
pub fn ring_m_run<R>(
    g: &mut GoalM<'_>,
    ring_id: Nat,
    x: impl FnOnce(&mut RingM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = RingContext::mk(ring_id, false);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `SemiringM.run semiringId x` (SemiringM.lean).
pub fn semiring_m_run<R>(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: impl FnOnce(&mut SemiringM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = SemiringContext::mk(semiring_id);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `NonCommRingM.run ringId x` (NonCommRingM.lean).
pub fn non_comm_ring_m_run<R>(
    g: &mut GoalM<'_>,
    ring_id: Nat,
    x: impl FnOnce(&mut NonCommRingM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = NonCommRingContext::mk(ring_id);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `NonCommSemiringM.run semiringId x` (NonCommSemiringM.lean).
pub fn non_comm_semiring_m_run<R>(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: impl FnOnce(&mut NonCommSemiringM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = NonCommSemiringContext::mk(semiring_id);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `withCheckCoeffDvd x` (RingM.lean): `x` with `checkCoeffDvd := true`.
pub fn with_check_coeff_dvd<R>(
    m: &mut RingM<'_>,
    x: impl FnOnce(&mut RingM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = m.ctx().clone().with_check_coeff_dvd(true);
    m.with_ctx(&ctx, |m| x(m))
}

fn apply_state_fn<T: Value>(f: &lean_obj::Obj, x: T) -> T {
    T::from_obj(lean_obj::closure::Closure::cast_ref(f).apply1(x.into_obj()))
}

fn call_x<M: lean_obj::monad::MonadHandle>(m: &mut M, x: &lean_obj::Obj) -> Res<lean_obj::Obj> {
    lean_obj::closure::Closure::cast_ref(x)
        .call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `RingM.run`'s C entry signature (`x` a Lean `RingM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.RingM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_ring_m_run(g: &mut GoalM<'_>, ring_id: Nat, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    ring_m_run(g, ring_id, |m| call_x(m, &x))
}

/// `SemiringM.run`'s C entry signature (`x` a Lean `SemiringM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_semiring_m_run(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    semiring_m_run(g, semiring_id, |m| call_x(m, &x))
}

/// `NonCommRingM.run`'s C entry signature (`x` a Lean `NonCommRingM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommRingM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_non_comm_ring_m_run(
    g: &mut GoalM<'_>,
    ring_id: Nat,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    non_comm_ring_m_run(g, ring_id, |m| call_x(m, &x))
}

/// `NonCommSemiringM.run`'s C entry signature (`x` a Lean `NonCommSemiringM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_non_comm_semiring_m_run(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    non_comm_semiring_m_run(g, semiring_id, |m| call_x(m, &x))
}

/// `modify' f` (`CommRing/Types.lean`): the ring extension's state updated by a Lean function.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.modify'", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_modify_prime(g: &mut GoalM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_with(g, |s| apply_state_fn(&f, s));
    Ok(())
}

/// `withCheckCoeffDvd`'s C entry signature (`x` a Lean `RingM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.withCheckCoeffDvd", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_with_check_coeff_dvd(m: &mut RingM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    with_check_coeff_dvd(m, |m| call_x(m, &x))
}

/// The values of the handwritten `Inhabited` instances (spec 002 FR16: built once per process, one
/// object per distinct closed term, as Lean's closed-term cache shares them). The derived ones
/// (`Semiring`, `Ring`, `CommRing`, `CommSemiring`, `State`) are lib.rs's `derived` line.
pub mod defaults {
    use lean_obj::{LeanLazy, Nat};
    use lean_types::List;
    use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly};
    use lean_types::lean::expr::Expr;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        EqCnstr, EqCnstrProof, EqCnstrProofApi,
    };
    use lean_types::prelude::*;

    names! {
        INHABITED_EXPR_DUMMY = "_inhabitedExprDummy";
    }

    /// `default : Expr` (`mkConst `_inhabitedExprDummy`).
    static EXPR_DEFAULT: LeanLazy<Expr> =
        LeanLazy::new(|| Expr::r#const(INHABITED_EXPR_DUMMY.get().clone(), List::nil()));
    /// `.core default default default default`.
    static EQ_CNSTR_PROOF: LeanLazy<EqCnstrProof> = LeanLazy::new(|| {
        let e = EXPR_DEFAULT.get().clone();
        let re: RingExpr =
            slean_init::lean_globals::init::grind::ring::comm_solver::INST_INHABITED_EXPR_DEFAULT
                .get()
                .clone();
        EqCnstrProof::core(e.clone(), e, re.clone(), re)
    });
    /// `{ p := default, h := default, sugar := 0, id := 0 }`.
    static EQ_CNSTR: LeanLazy<EqCnstr> = LeanLazy::new(|| {
        let p: Poly =
            slean_init::lean_globals::init::grind::ring::comm_solver::INST_INHABITED_POLY_DEFAULT
                .get()
                .clone();
        EqCnstr::mk(
            p,
            EQ_CNSTR_PROOF.get().clone(),
            Nat::small(0),
            Nat::small(0),
        )
    });

    /// `instInhabitedEqCnstrProof` (an `Inhabited` instance is its `default`).
    #[lean_obj::lean_export(
        "Lean.Meta.Grind.Arith.CommRing.instInhabitedEqCnstrProof",
        module = "Lean.Meta.Tactic.Grind.Arith.CommRing.Types"
    )]
    pub fn inst_inhabited_eq_cnstr_proof() -> EqCnstrProof {
        EQ_CNSTR_PROOF.get().clone()
    }
    /// `instInhabitedEqCnstr`.
    #[lean_obj::lean_export(
        "Lean.Meta.Grind.Arith.CommRing.instInhabitedEqCnstr",
        module = "Lean.Meta.Tactic.Grind.Arith.CommRing.Types"
    )]
    pub fn inst_inhabited_eq_cnstr() -> EqCnstr {
        EQ_CNSTR.get().clone()
    }
}
