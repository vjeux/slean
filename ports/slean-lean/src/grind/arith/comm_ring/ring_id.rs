//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingId.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring and semiring ids `Sym.Arith.classify?`
//! assigns, one class at a time.
//!
//! Safe code over lean-types handles; its C entries are
//! generated (by its `#[lean_export]` attributes).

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
    let r = crate::sym::arith::classify::classify_q(sym(g), &ty)?;
    Ok(LOption::from_option(pick(r.view()).cloned()))
}

/// `getCommRingId? type`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getCommRingId?", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_comm_ring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::CommRing { id } => Some(id),
        _ => None,
    })
}

/// `getNonCommRingId? type`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getNonCommRingId?", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_non_comm_ring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::NonCommRing { id } => Some(id),
        _ => None,
    })
}

/// `getCommSemiringId? type`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getCommSemiringId?", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_comm_semiring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::CommSemiring { id } => Some(id),
        _ => None,
    })
}

/// `getNonCommSemiringId? type`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getNonCommSemiringId?", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_non_comm_semiring_id(g: &mut GoalM<'_>, ty: Expr) -> Res {
    id_of(g, ty, |r| match r {
        ClassifyResultView::NonCommSemiring { id } => Some(id),
        _ => None,
    })
}

/// `ringExt`'s `isRelevantAtom?` (`Arith/CommRing.lean`): a relation over a type with a
/// commutative or non-commutative (semi)ring structure.
pub fn is_relevant_atom(g: &mut GoalM<'_>, e: Expr) -> Result<bool, Exception> {
    crate::grind::relevance::is_relation_over_with(g, &e, |g, a| {
        Ok(get_comm_ring_id(g, a.clone())?.get().is_some()
            || get_comm_semiring_id(g, a.clone())?.get().is_some()
            || get_non_comm_ring_id(g, a.clone())?.get().is_some()
            || get_non_comm_semiring_id(g, a)?.get().is_some())
    })
}
