//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Basic.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) on SAFETY.md's safe API: the order of keys (`Key.lt`) and the `noindex`
//! annotation, which compiled code calls on every insertion and lookup. Insertion itself
//! (`insertKeyValue`, which takes `[BEq α]`) is specialized into each caller by Lean's compiler,
//! so it stays Lean's, as do the formatting functions and `keysAsPattern`.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};
use slean_core::rt::views::*;

slean_core::static_name! {
    N_NOINDEX = "noindex";
}

/// `mkNoindexAnnotation e`.
pub fn mk_noindex_annotation(e: Expr) -> Expr {
    lc::expr::mk_annotation(N_NOINDEX.get().clone(), e)
}

/// `hasNoindexAnnotation e`.
pub fn has_noindex_annotation(e: &Expr) -> bool {
    lc::expr::annotation_q(N_NOINDEX.get(), e).get().is_some()
}

/// The constructor index of a key (`Key.ctorIdx`).
fn key_ctor_idx(k: &Key) -> u8 {
    match k.view() {
        KeyView::Star => 0,
        KeyView::Other => 1,
        KeyView::Lit { .. } => 2,
        KeyView::Fvar { .. } => 3,
        KeyView::Const { .. } => 4,
        KeyView::Arrow => 5,
        KeyView::Proj { .. } => 6,
        _ => unreachable!("Key: a constructor"),
    }
}

/// `Key.lt`: the order of a node's children.
pub fn key_lt(a: &Key, b: &Key) -> bool {
    match (a.view(), b.view()) {
        (KeyView::Lit { a0: v1 }, KeyView::Lit { a0: v2 }) => lit_lt(v1, v2),
        (KeyView::Fvar { a0: n1, a1: x1 }, KeyView::Fvar { a0: n2, a1: x2 }) => {
            lc::data::name::quick_lt(n1.name(), n2.name()) || (n1 == n2 && x1 < x2)
        }
        (KeyView::Const { a0: n1, a1: x1 }, KeyView::Const { a0: n2, a1: x2 }) => {
            lc::data::name::quick_lt(n1, n2) || (n1 == n2 && x1 < x2)
        }
        (
            KeyView::Proj {
                a0: s1,
                a1: i1,
                a2: x1,
            },
            KeyView::Proj {
                a0: s2,
                a1: i2,
                a2: x2,
            },
        ) => {
            lc::data::name::quick_lt(s1, s2)
                || (s1 == s2 && i1 < i2)
                || (s1 == s2 && i1 == i2 && x1 < x2)
        }
        _ => key_ctor_idx(a) < key_ctor_idx(b),
    }
}

/// `v₁ < v₂` on literals (`Literal.lt`).
fn lit_lt(a: &Literal, b: &Literal) -> bool {
    lc::expr::literal_lt(a, b)
}

/// The ported declarations with the signatures of their compiled code (type parameters erased
/// to `Obj`), for the generated exports (`ports.txt`, `gen/exports.rs`).
pub mod exports {
    use super::*;

    /// `Key.lt a b`.
    pub fn lt(a: &Key, b: &Key) -> bool {
        key_lt(a, b)
    }

    /// `hasNoindexAnnotation e`.
    pub fn has_noindex_annotation(e: &Expr) -> bool {
        super::has_noindex_annotation(e)
    }
}
