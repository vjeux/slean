//! `src/Lean/Meta/DiscrTree/Types.lean` (Lean v4.36.0, Copyright Microsoft Corporation, Apache 2.0): `Key.hash`, by its Lean
//! name. (It's lean-types' `Hashable` of a key, which every lookup in a tree runs.)

#![forbid(unsafe_code)]

/// The ported declarations with the signatures of their compiled code, for the generated exports
/// (by its `#[lean_export]` attributes).
pub mod exports {

    use lean_types::lean::meta::discr_tree::types::Key;

    /// `Key.hash k`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.hash", boxed)]
    pub fn hash(k: &Key) -> u64 {
        slean_rt::containers::Key::key_hash(k)
    }
}
