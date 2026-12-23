//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Key.hash`, which every lookup in a tree runs. The
//! derived instances (`BEq`, `Repr`, `Inhabited`) are never ported by hand: they
//! stay Lean's until lean-derive generates them, like the module's eliminators.

#![forbid(unsafe_code)]

use lean_obj::{HashEq, Lean, Value};
use lean_types::init::prelude::NameApi;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

/// `Key.hash`.
pub fn key_hash(k: &Key) -> u64 {
    match k.view() {
        KeyView::Const { a0, a1 } => mix_hash(5237, mix_hash(a0.hash(), a1.low_u64())),
        KeyView::Fvar { a0, a1 } => mix_hash(3541, mix_hash(lean_hash(a0), a1.low_u64())),
        KeyView::Lit { a0 } => mix_hash(1879, lean_hash(a0)),
        KeyView::Star => 7883,
        KeyView::Other => 2411,
        KeyView::Arrow => 17,
        KeyView::Proj { a0, a1, a2 } => mix_hash(a2.low_u64(), mix_hash(a0.hash(), a1.low_u64())),
        _ => unreachable!("Key: a constructor"),
    }
}

/// `hash x` by the type's own `Hashable` instance (lean-types' HashEq).
fn lean_hash<K: HashEq>(x: &Lean<K>) -> u64 {
    K::lean_hash(x.as_obj())
}

/// The ported declarations with the signatures of their compiled code, for the generated exports
/// (by its `#[lean_export]` attributes).
pub mod exports {

    use super::*;

    /// `Key.hash k`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.hash", boxed)]
    pub fn hash(k: &Key) -> u64 {
        key_hash(k)
    }
}
