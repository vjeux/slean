//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/CastLike.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the envelope embeddings grind's solvers create
//! (`Grind.Ring.OfSemiring.toQ`, `Grind.IntModule.OfNatModule.toQ`) and the cast-like functions
//! (those, `NatCast.natCast` and `IntCast.intCast`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::name;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};

name! {
    OF_SEMIRING_TO_Q = "Lean.Grind.Ring.OfSemiring.toQ",
    OF_NAT_MODULE_TO_Q = "Lean.Grind.IntModule.OfNatModule.toQ",
    NAT_CAST = "NatCast.natCast",
    INT_CAST = "IntCast.intCast",
}

/// `isEnvelopeEmbeddingDeclName declName`: the embedding into an envelope type created by a
/// `grind` solver, e.g., the ring solver's `Grind.Ring.OfSemiring.toQ`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.CastLike.0.Lean.Meta.Grind.isEnvelopeEmbeddingDeclName",
    boxed
)]
pub fn is_envelope_embedding_decl_name(decl_name: &Name) -> bool {
    decl_name == OF_SEMIRING_TO_Q.get() || decl_name == OF_NAT_MODULE_TO_Q.get()
}

/// `isEnvelopeEmbeddingFn f`: `f` is a constant naming an envelope embedding.
#[lean_obj::lean_export("Lean.Meta.Grind.isEnvelopeEmbeddingFn", boxed)]
pub fn is_envelope_embedding_fn(f: &Expr) -> bool {
    matches!(f.view(), ExprView::Const { decl_name, .. } if is_envelope_embedding_decl_name(decl_name))
}

/// `isCastLikeDeclName declName`: an envelope embedding, `NatCast.natCast` or `IntCast.intCast`.
#[lean_obj::lean_export("Lean.Meta.Grind.isCastLikeDeclName", boxed)]
pub fn is_cast_like_decl_name(decl_name: &Name) -> bool {
    is_envelope_embedding_decl_name(decl_name)
        || decl_name == NAT_CAST.get()
        || decl_name == INT_CAST.get()
}

/// `isCastLikeFn f`: `f` is a constant whose name is cast-like.
#[lean_obj::lean_export("Lean.Meta.Grind.isCastLikeFn", boxed)]
pub fn is_cast_like_fn(f: &Expr) -> bool {
    matches!(f.view(), ExprView::Const { decl_name, .. } if is_cast_like_decl_name(decl_name))
}

/// `isCastLikeApp e`: `isCastLikeFn e.getAppFn`.
#[lean_obj::lean_export("Lean.Meta.Grind.isCastLikeApp", boxed)]
pub fn is_cast_like_app(e: &Expr) -> bool {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    is_cast_like_fn(f)
}
