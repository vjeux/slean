//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/CastLike.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the cast-like functions grind's solvers introduce
//! (`Grind.Ring.OfSemiring.toQ`, `Grind.IntModule.OfNatModule.toQ`, `NatCast.natCast`,
//! `IntCast.intCast`).
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use slean_sym::name;

name! {
    OF_SEMIRING_TO_Q = "Lean.Grind.Ring.OfSemiring.toQ",
    OF_NAT_MODULE_TO_Q = "Lean.Grind.IntModule.OfNatModule.toQ",
    NAT_CAST = "NatCast.natCast",
    INT_CAST = "IntCast.intCast",
}

/// `isCastLikeDeclName declName`.
#[allow(unreachable_code)]
pub fn is_cast_like_decl_name(decl_name: &Name) -> bool {
    // spec 036 FR4: v4.37 changed this function (port-drift); its compiled original runs there.
    slean_version::if_ge_4_37! {
        return crate::v437::is_cast_like_decl_name(decl_name);
    }
    [
        OF_SEMIRING_TO_Q.get(),
        OF_NAT_MODULE_TO_Q.get(),
        NAT_CAST.get(),
        INT_CAST.get(),
    ]
    .into_iter()
    .any(|n| decl_name == n)
}

/// `isCastLikeFn f`: `f` is a constant whose name is cast-like.
pub fn is_cast_like_fn(f: &Expr) -> bool {
    matches!(f.view(), ExprView::Const { decl_name, .. } if is_cast_like_decl_name(decl_name))
}

/// `isCastLikeApp e`: `isCastLikeFn e.getAppFn`.
pub fn is_cast_like_app(e: &Expr) -> bool {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    is_cast_like_fn(f)
}
