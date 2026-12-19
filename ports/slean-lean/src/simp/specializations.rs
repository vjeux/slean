//! Simp's specializations compiled code downstream calls (spec 016's downstream targets:
//! Mathlib's objects call them by symbol), hand-ported from their generic declarations' sources
//! (spec 006 DEC-7): the discrimination tree's `PersistentHashMap` operations at its keys and the
//! theorem set's at its origins.

use lean_obj::{LArray, Obj, Value as _};
use lean_types::lean::meta::discr_tree::types::Key;
use lean_types::lean::meta::tactic::simp::simp_theorems::Origin;
use slean_rt::containers::key::KeyOps;

/// `Array.finIdxOf? keys k` of discrimination tree keys (`PersistentHashMap.alterAux`'s collision
/// node lookup in `DiscrTree.insertKeyValue`, at `addSimpTheorem`): the index of the first key
/// equal to `k` (the derived `BEq Key`), if any.
#[lean_obj::lean_export(
    "Array.finIdxOf?._at_.Lean.PersistentHashMap.alterAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.SimpTheorems.addSimpTheorem.spec_0.spec_1.spec_5",
    boxed
)]
pub fn discr_tree_keys_fin_idx_of(keys: &Obj, k: &Obj) -> Obj {
    use slean_rt::containers::Key as _;
    let k = Key::cast_ref(k);
    match LArray::<Key>::cast_ref(keys)
        .iter()
        .position(|x| x.key_eq(k))
    {
        Some(i) => Obj::new_ctor(1, [lean_obj::Nat::small(i).into_obj()], 0).finish(),
        None => Obj::boxed(0),
    }
}

/// `PersistentHashMap.insertAux n h depth k v` of a discrimination tree's root (keys hashed by
/// `Key.hash`, compared by the derived `BEq Key`; `alterAux`'s insertion in
/// `DiscrTree.insertKeyValue`, at `addSimpTheorem`).
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.insertAux._at_.Lean.PersistentHashMap.alterAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.SimpTheorems.addSimpTheorem.spec_0.spec_1.spec_6._redArg",
    boxed
)]
pub fn discr_tree_root_insert_aux(n: Obj, h: usize, depth: usize, k: Obj, v: Obj) -> Obj {
    slean_rt::containers::phash_map::raw::insert_aux(
        &slean_rt::containers::key::Static::<Key>::OPS,
        n,
        h as u64,
        depth,
        k,
        v,
    )
}

/// `Origin`'s `Hashable` and `BEq` instances (SimpTheorems.lean).
struct OriginOps;

impl KeyOps for OriginOps {
    fn hash(&self, k: &Obj) -> u64 {
        crate::simp::simp_theorems::origin_hash(Origin::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        crate::simp::simp_theorems::origin_beq(Origin::cast_ref(a), Origin::cast_ref(b))
    }
}

/// `PersistentHashMap.contains m k` of a `PHashSet Origin` (`eraseIfExists`'s
/// `d.lemmaNames.contains thmId`; a set is its map).
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.contains._at_._private.Lean.Meta.Tactic.Simp.SimpTheorems.0.Lean.Meta.eraseIfExists.spec_0._redArg",
    boxed
)]
pub fn origin_set_contains(m: &Obj, k: &Obj) -> u8 {
    let ops = OriginOps;
    let h = ops.hash(k);
    u8::from(slean_rt::containers::phash_map::raw::find_entry_aux(&ops, m, h, k).is_some())
}
