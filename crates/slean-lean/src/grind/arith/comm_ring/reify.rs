//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Reify.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): reification at the solver monads, through
//! `Sym.Arith.reifyRing?`/`reifySemiring?` (slean-sym, generic over the monad's classes) with
//! the monads' instances ([`super::arith_insts`]). Entries from export!.

use super::arith_insts::{NcRingArith, NcSemiringArith, RingArith, SemiringArith};
use crate::grind::handles::Res;
use crate::sym::arith::reify::{reify_ring_q, reify_semiring_q};
use lean_types::Option as LOption;
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::expr::Expr;
use lean_types::monad::{NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;

/// `reify? e skipVar`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.reify?", boxed)]
pub fn reify_q(m: &mut RingM<'_>, e: Expr, skip_var: bool) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(reify_ring_q(
        &mut RingArith(m),
        &e,
        skip_var,
    )?))
}

/// `ncreify? e skipVar`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.ncreify?", boxed)]
pub fn ncreify_q(m: &mut NonCommRingM<'_>, e: Expr, skip_var: bool) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(reify_ring_q(
        &mut NcRingArith(m),
        &e,
        skip_var,
    )?))
}

/// `sreify? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.sreify?", boxed)]
pub fn sreify_q(m: &mut SemiringM<'_>, e: Expr) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(reify_semiring_q(
        &mut SemiringArith(m),
        &e,
    )?))
}

/// `ncsreify? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.ncsreify?", boxed)]
pub fn ncsreify_q(m: &mut NonCommSemiringM<'_>, e: Expr) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(reify_semiring_q(
        &mut NcSemiringArith(m),
        &e,
    )?))
}
