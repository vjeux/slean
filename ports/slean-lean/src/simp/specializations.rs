//! Simp's specializations compiled code downstream calls (spec 016's downstream targets:
//! compiled objects outside Lean call them by symbol), hand-ported from their generic
//! declarations' sources (spec 006 DEC-7): the theorem set's `PersistentHashMap` operations at its
//! origins. v4.35.0 compiles `addSimpTheorem`'s discrimination tree insertion without v4.36.0's
//! `…addSimpTheorem.spec_0.spec_1.spec_5`/`spec_6` specializations, so they have no entries here.

use lean_obj::{Obj, Value as _};
use lean_types::lean::meta::tactic::simp::simp_theorems::Origin;
use slean_rt::containers::key::KeyOps;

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
