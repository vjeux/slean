//! Ports of the first-order simprocs of Lean v4.35.0's bv_decide normalizer passes (Copyright
//! (c) 2024-2025 Lean FRO, LLC, Apache 2.0): `Normalize/ShortCircuit.lean` (`shortCircuitProc`).
//! The passes themselves (`Pass` closures over `PreProcessM`, `withContext` continuations,
//! method combinators) stay Lean's.

use crate::core::rt::trace::MetaStack;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::SimpM;
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

type Res<T> = Result<T, Exception>;

crate::name! {
    BEQ_BEQ = "BEq.beq",
    BITVEC = "BitVec",
    BOOL_AND = "Bool.and",
    BOOL_NOT = "Bool.not",
    BOOL_APPLY_COND = "Bool.apply_cond",
    COND = "cond",
    ITE = "ite",
    APPLY_ITE = "apply_ite",
    HMUL = "HMul.hMul",
    MUL_BEQ_MUL_SC_RIGHT = "Std.Tactic.BVDecide.Normalize.BitVec.mul_beq_mul_short_circuit_right",
    MUL_BEQ_MUL_SC_LEFT = "Std.Tactic.BVDecide.Normalize.BitVec.mul_beq_mul_short_circuit_left",
}

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn le(e: &Expr, f: &Name, n: usize) -> Option<Vec<Expr>> {
    let (h, args) = spine(e);
    app_of(&h, &args, f, n).map(|a| a.to_vec())
}

/// The `SymM` layer of a `SimpM` handle.
fn sym<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut lean_types::monad::SymM<'a> {
    d.inner_mut().inner_mut()
}

// ----- ShortCircuit.lean

/// `shortCircuitProc e`: `(a * b == a * c) = !(!(b == c) && !(a * b == a * c))` and its mirror,
/// every result marked done (`withDoneResult`).
pub fn short_circuit_proc(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    Ok(super::basic::with_done_result(short_circuit_core(d, e)?))
}

fn short_circuit_core(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let Some(a) = le(e, BEQ_BEQ.get(), 4) else {
        return Ok(rfl());
    };
    let (alpha, inst, lhs, rhs) = (&a[0], &a[1], &a[2], &a[3]);
    let Some(b) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w = &b[0];
    let Some(l) = le(lhs, HMUL.get(), 6) else {
        return Ok(rfl());
    };
    let Some(r) = le(rhs, HMUL.get(), 6) else {
        return Ok(rfl());
    };
    let (llhs, lrhs, rlhs, rrhs) = (&l[4], &l[5], &r[4], &r[5]);
    let beq = |x: &Expr, y: &Expr| {
        app(
            Expr::r#const(
                BEQ_BEQ.get().clone(),
                lean_types::List::cons(Level::zero(), lean_types::List::nil()),
            ),
            &[alpha, inst, x, y],
        )
    };
    let not = |x: Expr| Expr::app(c(BOOL_NOT.get()), x);
    let (cmp, lemma, args): (Expr, &Name, [&Expr; 3]) =
        if crate::sym::expr_ptr::is_same_expr(llhs, rlhs) {
            (
                beq(lrhs, rrhs),
                MUL_BEQ_MUL_SC_RIGHT.get(),
                [llhs, lrhs, rrhs],
            )
        } else if crate::sym::expr_ptr::is_same_expr(lrhs, rrhs) {
            (
                beq(llhs, rlhs),
                MUL_BEQ_MUL_SC_LEFT.get(),
                [llhs, rlhs, lrhs],
            )
        } else {
            return Ok(rfl());
        };
    let condition1 = not(cmp);
    let condition2 = not(e.clone());
    let condition = crate::sym::sym_m::share(
        sym(d),
        not(app(c(BOOL_AND.get()), &[&condition1, &condition2])),
    )?;
    let proof = app(c(lemma), &[w, args[0], args[1], args[2]]);
    Ok(R::step(condition, proof, false, false))
}

// ----- C entries (the compiled signatures' argument forms)

/// `shortCircuitProc e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.ShortCircuit.0.Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitProc",
    boxed
)]
pub fn entry_short_circuit_proc(d: &mut SimpM<'_>, e: Expr) -> Res<R> {
    short_circuit_proc(d, &e)
}
