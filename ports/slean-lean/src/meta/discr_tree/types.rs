//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Key.hash`, which every lookup in a tree runs. The
//! derived instances (`BEq`, `Repr`, `Inhabited`) are never ported by hand: they
//! stay Lean's until lean-derive generates them, like the module's eliminators.

#![forbid(unsafe_code)]

use lean_obj::{HashEq, Lean, Nat, Value};
use lean_types::init::prelude::NameApi;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

/// `hash n` for a natural number: `UInt64.ofNat n`, its value modulo 2⁶⁴.
fn nat_hash(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// `Key.hash`.
pub fn key_hash(k: &Key) -> u64 {
    match k.view() {
        KeyView::Const { a0, a1 } => mix_hash(5237, mix_hash(a0.hash(), nat_hash(a1))),
        KeyView::Fvar { a0, a1 } => mix_hash(3541, mix_hash(lean_hash(a0), nat_hash(a1))),
        KeyView::Lit { a0 } => mix_hash(1879, lean_hash(a0)),
        KeyView::Star => 7883,
        KeyView::Other => 2411,
        KeyView::Arrow => 17,
        KeyView::Proj { a0, a1, a2 } => mix_hash(nat_hash(a2), mix_hash(a0.hash(), nat_hash(a1))),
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

    lean_obj::import! {
        /// `Key.hash` as a native closure.
        pap fn key_hash_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_DiscrTree_Key_hash___boxed" / 1;
    }

    /// `instance : Hashable Key := ⟨Key.hash⟩` (spec 016: the one-field class is the native
    /// closure of the exported `Key.hash`).
    #[lean_obj::lean_export(
        "Lean.Meta.DiscrTree.instHashableKey",
        module = "Lean.Meta.DiscrTree.Types"
    )]
    pub fn inst_hashable_key() -> lean_types::init::prelude::Hashable<Key> {
        lean_obj::Value::from_obj(lean_obj::Value::into_obj(key_hash_pap()))
    }
    use super::*;

    /// `Key.hash k`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.hash", boxed)]
    pub fn hash(k: &Key) -> u64 {
        key_hash(k)
    }
}
