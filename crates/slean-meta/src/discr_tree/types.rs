//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the derived `BEq Key`, which every lookup in a tree runs.
//! The module's other declarations (`Key.hash`, the eliminators, `Repr`, `Inhabited`) are Lean's,
//! forwarded by the generated exports.

#![forbid(unsafe_code)]

use lean_types::lean::meta::discr_tree::types::{Key, KeyView};

/// The derived `BEq Key`: the same constructor and equal fields.
pub fn key_beq(a: &Key, b: &Key) -> bool {
    match (a.view(), b.view()) {
        (KeyView::Star, KeyView::Star)
        | (KeyView::Other, KeyView::Other)
        | (KeyView::Arrow, KeyView::Arrow) => true,
        (KeyView::Lit { a0: x }, KeyView::Lit { a0: y }) => x == y,
        (KeyView::Fvar { a0: x, a1: i }, KeyView::Fvar { a0: y, a1: j }) => x == y && i == j,
        (KeyView::Const { a0: x, a1: i }, KeyView::Const { a0: y, a1: j }) => x == y && i == j,
        (
            KeyView::Proj {
                a0: s,
                a1: i,
                a2: n,
            },
            KeyView::Proj {
                a0: s2,
                a1: i2,
                a2: n2,
            },
        ) => s == s2 && i == i2 && n == n2,
        _ => false,
    }
}

/// The ported declarations with the signatures of their compiled code, for the generated exports
/// (`ports.txt`, `gen/exports.rs`).
pub mod exports {
    use super::*;

    /// `instBEqKey.beq a b`.
    pub fn beq(a: &Key, b: &Key) -> bool {
        key_beq(a, b)
    }
}
