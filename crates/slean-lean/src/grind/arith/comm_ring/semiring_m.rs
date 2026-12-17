//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SemiringM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0), in part: `SemiringM`'s semiring records and
//! solver states, the semiring of each term, and `Expr.denoteAsRingExpr` (the ring operations
//! through `SemiringM`'s instances on slean-sym's `Sym.Arith` getters). `mkSVarCore` (generic)
//! stays Lean's.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::ring_m::{get_prime, modify_with};
use super::types::CompatCommSemiringState as SemiringState;
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, report_issue, sym, throw_error};
use crate::m;
use lean_containers::PersistentHashMapExt;
use lean_obj::{Nat, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::{CommRing, CommSemiring};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::{GoalM, SemiringM};
use lean_types::prelude::*;

/// `getSemiringId`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getSemiringId", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_semiring_id(m: &mut SemiringM<'_>) -> Res<Nat> {
    Ok(m.ctx().semiring_id().clone())
}

/// `SemiringM.getCommSemiring`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.getCommSemiring", boxed)]
pub fn get_comm_semiring(m: &mut SemiringM<'_>) -> Res<CommSemiring> {
    let s = crate::sym::arith::types::get_arith_state(sym(m.inner_mut()))?;
    let i = m.ctx().semiring_id().to_small().unwrap_or(usize::MAX);
    match s.semirings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid semiringId"),
        ),
    }
}

/// `SemiringM.getCommRing`: the ring of the semiring's envelope.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.getCommRing", boxed)]
pub fn get_comm_ring(m: &mut SemiringM<'_>) -> Res<CommRing> {
    let s = crate::sym::arith::types::get_arith_state(sym(m.inner_mut()))?;
    let ring_id = get_comm_semiring(m)?.ring_id().clone();
    match ring_id.to_small().and_then(|i| s.rings().get(i)) {
        Some(r) => Ok(r.clone()),
        None => throw_error(m.inner_mut(), m!("`grind` internal error, invalid ringId")),
    }
}

/// `SemiringM.getSemiringState`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.getSemiringState", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_semiring_state(m: &mut SemiringM<'_>) -> Res<SemiringState> {
    let s = get_prime(m.inner_mut())?;
    Ok(crate::grind::arith::comm_ring::types::state_get_semiring(
        &s,
        m.ctx().semiring_id(),
    ))
}

/// `getTermSemiringId? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getTermSemiringId?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_semiring_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_semiring_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `setTermSemiringId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setTermSemiringId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn set_term_semiring_id(m: &mut SemiringM<'_>, e: Expr) -> Res<()> {
    let id = get_semiring_id(m)?;
    if let Some(id2) = get_term_semiring_id_q(m.inner_mut(), &e)?.get().cloned() {
        if id2 != id {
            report_issue(
                m.inner_mut(),
                m!("expression in two different semirings", indent_expr(&e)),
            )?;
        }
        return Ok(());
    }
    modify_with(m.inner_mut(), move |s| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_semiring_id())
            .clone()
            .insert(ExprPtr::mk(e), id);
        s.with_expr_to_semiring_id(map.into_obj())
    });
    Ok(())
}

/// `Array.modify a i f`: `a` with its `i`-th element replaced by `f` of it (unchanged out of
/// range).
fn arr_modify<T: lean_obj::Value + Clone>(
    a: &lean_obj::LArray<T>,
    i: usize,
    f: impl FnOnce(T) -> T,
) -> lean_obj::LArray<T> {
    let mut v: Vec<T> = a.iter().cloned().collect();
    if let Some(x) = v.get_mut(i) {
        *x = f(x.clone());
    }
    lean_obj::LArray::from_vec(v)
}

/// `SemiringM.modifyCommSemiring f`: the semiring's record in the arithmetic state updated.
pub fn modify_comm_semiring(
    m: &mut SemiringM<'_>,
    f: impl FnOnce(CommSemiring) -> CommSemiring,
) -> Res<()> {
    use lean_types::lean::meta::sym::arith::types::StateApi as ArithStateApi;
    let i = get_semiring_id(m)?.to_small().unwrap_or(usize::MAX);
    crate::sym::arith::types::modify_arith_state(
        crate::grind::handles::sym(m.inner_mut()),
        move |s| {
            let a = arr_modify(s.semirings(), i, f);
            s.with_semirings(a)
        },
    );
    Ok(())
}

/// `SemiringM.modifyCommRing f`: the record of the semiring's ring updated.
pub fn modify_comm_ring(m: &mut SemiringM<'_>, f: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
    use lean_types::lean::meta::sym::arith::types::{CommSemiringApi, StateApi as ArithStateApi};
    let i = get_comm_semiring(m)?
        .ring_id()
        .to_small()
        .unwrap_or(usize::MAX);
    crate::sym::arith::types::modify_arith_state(
        crate::grind::handles::sym(m.inner_mut()),
        move |s| {
            let a = arr_modify(s.rings(), i, f);
            s.with_rings(a)
        },
    );
    Ok(())
}

/// `SemiringM.modifyCommSemiring`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.modifyCommSemiring", boxed, red_arg(x0, x1 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_modify_comm_semiring(m: &mut SemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_comm_semiring(m, move |x| {
        CommSemiring::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    })
}

/// `SemiringM.modifyCommRing`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.modifyCommRing", boxed)]
pub fn entry_modify_comm_ring(m: &mut SemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_comm_ring(m, move |x| {
        CommRing::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    })
}

/// `SemiringM.modifySemiringState`'s C entry signature (`f` a Lean function; the update is
/// `State.modifySemiring`, Rust in `types`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.modifySemiringState", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_modify_semiring_state(m: &mut SemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    crate::grind::arith::comm_ring::types::modify_semiring_state(m, move |s| {
        SemiringState::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(s.into_obj()))
    });
    Ok(())
}

/// `Expr.denoteAsRingExpr.go e` (private): the semiring expression as a term of the ring it
/// embeds in (`toQ` on variables, which are internalized with generation `gen`).
fn denote_as_ring_expr_go(
    m: &mut SemiringM<'_>,
    gen_: &Nat,
    e: &lean_types::init::grind::ring::comm_solver::Expr,
) -> Res<Expr> {
    use lean_types::init::grind::ring::comm_solver::ExprView as RExpr;
    match e.view() {
        RExpr::Num { k } => {
            crate::sym::arith::denote_expr::denote_num(&mut super::arith_insts::SemiringArith(m), k)
        }
        RExpr::NatCast { k } => crate::sym::arith::denote_expr::denote_num(
            &mut super::arith_insts::SemiringArith(m),
            &lean_obj::Int::of_nat(k),
        ),
        RExpr::Var { i } => {
            let to_q = crate::sym::arith::functions::get_to_q_fn(
                &mut super::arith_insts::SemiringArith(m),
            )?;
            let s = get_semiring_state(m)?;
            let vars = lean_types::lean::data::persistent_array::PersistentArray::<Expr>::cast_ref(
                crate::grind::arith::comm_ring::types::comm_semiring_state_vars(&s),
            );
            // `vars[x]!`: `default` (with Lean's out-of-bounds panic) past the end.
            let v = match i
                .to_small()
                .and_then(|i| lean_containers::PersistentArrayExt::get(vars, i).cloned())
            {
                Some(v) => v,
                None => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                    ::lean_obj::retype_ref(
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                    ),
                    lean_obj::LString::new(
                        "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
                    ),
                )),
            };
            let e = crate::sym::sym_m::share_common(
                crate::grind::handles::sym(m.inner_mut()),
                Expr::app(to_q, v),
            )?;
            crate::grind::internalize::internalize_impl(
                m.inner_mut(),
                e.clone(),
                gen_.clone(),
                LOption::none(),
            )?;
            Ok(e)
        }
        RExpr::Add { a, b } => {
            let f = crate::sym::arith::functions::get_add_fn(
                &mut super::arith_insts::SemiringArith(m),
            )?;
            let a = denote_as_ring_expr_go(m, gen_, a)?;
            let b = denote_as_ring_expr_go(m, gen_, b)?;
            Ok(Expr::app(Expr::app(f, a), b))
        }
        RExpr::Mul { a, b } => {
            let f = crate::sym::arith::functions::get_mul_fn(
                &mut super::arith_insts::SemiringArith(m),
            )?;
            let a = denote_as_ring_expr_go(m, gen_, a)?;
            let b = denote_as_ring_expr_go(m, gen_, b)?;
            Ok(Expr::app(Expr::app(f, a), b))
        }
        RExpr::Pow { a, k } => {
            let f = crate::sym::arith::functions::get_pow_fn(
                &mut super::arith_insts::SemiringArith(m),
            )?;
            let a = denote_as_ring_expr_go(m, gen_, a)?;
            Ok(Expr::app(
                Expr::app(f, a),
                crate::data::vocab::expr::mk_nat_lit(k.clone()),
            ))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM.0.Lean.Grind.CommRing.Expr.denoteAsRingExpr.go Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM:131:39: unreachable code has been reached",
        ),
    }
}

/// `CommRing.Expr.denoteAsRingExpr e gen`: [`denote_as_ring_expr_go`], maximally shared.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.denoteAsRingExpr", boxed)]
pub fn expr_denote_as_ring_expr(
    m: &mut SemiringM<'_>,
    e: lean_types::init::grind::ring::comm_solver::Expr,
    gen_: Nat,
) -> Res<Expr> {
    let r = denote_as_ring_expr_go(m, &gen_, &e)?;
    crate::sym::sym_m::share_common(crate::grind::handles::sym(m.inner_mut()), r)
}

/// `Expr.denoteAsRingExpr.go`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM.0.Lean.Grind.CommRing.Expr.denoteAsRingExpr.go",
    boxed
)]
pub fn entry_denote_as_ring_expr_go(
    m: &mut SemiringM<'_>,
    gen_: Nat,
    e: lean_types::init::grind::ring::comm_solver::Expr,
) -> Res<Expr> {
    denote_as_ring_expr_go(m, &gen_, &e)
}
