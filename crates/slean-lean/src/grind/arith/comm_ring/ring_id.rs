//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingId.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring and semiring ids `Sym.Arith.classify?`
//! assigns, one class at a time.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use crate::grind::handles::sym;
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::ClassifyResultView;
use lean_types::monad::GoalM;
use lean_types::prelude::*;

type Res = Result<LOption<Nat>, Exception>;

/// The id `classify? type` gives, when `pick` selects its class.
fn id_of(
    g: &mut GoalM<'_>,
    ty: Expr,
    pick: impl FnOnce(ClassifyResultView<'_>) -> Option<&Nat>,
) -> Res {
    // v4.37: slean-sym's `classify?` port takes the type borrowed there.
    let r = slean_version::if_else_ge_4_37!({
        crate::sym::arith::classify::classify_q(sym(g), &ty)?
    } else {
        crate::sym::arith::classify::entry_classify_q(sym(g), ty)?
    });
    Ok(LOption::from_option(pick(r.view()).cloned()))
}

/// `getCommRingId? type`.
pub fn get_comm_ring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::CommRing { id } => Some(id),
        _ => None,
    })
}

/// `getNonCommRingId? type`.
pub fn get_non_comm_ring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::NonCommRing { id } => Some(id),
        _ => None,
    })
}

/// `getCommSemiringId? type`.
pub fn get_comm_semiring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::CommSemiring { id } => Some(id),
        _ => None,
    })
}

/// `getNonCommSemiringId? type`.
pub fn get_non_comm_semiring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::NonCommSemiring { id } => Some(id),
        _ => None,
    })
}
