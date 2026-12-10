//! Port of Lean v4.36.0's `src/Lean/Util/PtrSet.lean` (Copyright Leonardo de Moura, Apache 2.0):
//! hash sets and maps of objects keyed by their address (`Ptr α`, represented as the object
//! itself). The `Hashable`/`BEq` instances of `Ptr α` are constants and stay compiled; these
//! operations hash and compare addresses as those instances do.

use lean_containers::hash_map::raw;
use lean_containers::key::KeyOps;
use lean_obj::{Nat, Obj};
use lean_types::prelude::*;

/// `instHashablePtr`/`instBEqPtr`: `hash64 (ptrAddrUnsafe a).toUInt64` and address equality.
struct PtrOps;

impl KeyOps for PtrOps {
    fn hash(&self, k: &Obj) -> u64 {
        slean_leanobj::statics::mix_hash(k.addr() as u64, 11)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.addr() == b.addr()
    }
}

fn capacity(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `Lean.mkPtrSet capacity`: `Std.HashSet.emptyWithCapacity capacity`.
pub fn mk_ptr_set(capacity_: &Nat) -> Obj {
    raw::empty(capacity(capacity_))
}

/// `Lean.PtrSet.insert s a`: `Std.HashSet.insert` (the stored element kept when present).
pub fn ptr_set_insert(s: Obj, a: Obj) -> Obj {
    raw::insert(&PtrOps, s, a, Obj::boxed(0), false)
}

/// `Lean.PtrSet.contains s a`.
pub fn ptr_set_contains(s: &Obj, a: Obj) -> bool {
    raw::find_entry(&PtrOps, s, &a).is_some()
}

/// `Lean.mkPtrMap capacity`: `Std.HashMap.emptyWithCapacity capacity`.
pub fn mk_ptr_map(capacity_: &Nat) -> Obj {
    raw::empty(capacity(capacity_))
}

/// `Lean.PtrMap.insert s a b`: `Std.HashMap.insert` (an existing entry replaced).
pub fn ptr_map_insert(s: Obj, a: Obj, b: Obj) -> Obj {
    raw::insert(&PtrOps, s, a, b, true)
}

/// `Lean.PtrMap.contains s a`.
pub fn ptr_map_contains(s: &Obj, a: Obj) -> bool {
    raw::find_entry(&PtrOps, s, &a).is_some()
}

/// `Lean.PtrMap.find? s a`: `Std.HashMap.get?`.
pub fn ptr_map_find_q(s: &Obj, a: Obj) -> lean_types::Option<Obj> {
    match raw::find_entry(&PtrOps, s, &a) {
        Some((_, v)) => lean_types::Option::some(v.clone()),
        None => lean_types::Option::none(),
    }
}
