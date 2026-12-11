//! Port of Lean v4.36.0's `src/Lean/Util/PtrSet.lean` (Copyright Leonardo de Moura, Apache 2.0):
//! hash sets and maps of objects keyed by their address (`Ptr α`, represented as the object
//! itself). The `Hashable`/`BEq` instances of `Ptr α` hash and compare addresses; the operations do
//! the same.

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

// The instances (spec 002 FR16: closed terms built once per process) and the compiler's
// `_redArg` forms compiled callers reach (raw objects).

lean_obj::import! {
    pap fn inst_beq_ptr_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_instBEqPtr___redArg___lam__0___boxed" / 2;
    pap fn inst_hashable_ptr_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_instHashablePtr___redArg___lam__0___boxed" / 1;
}

/// `beq a b := ptrAddrUnsafe a == ptrAddrUnsafe b` (`Lean.instBEqPtr._redArg._lam_0`).
pub fn inst_beq_ptr_lam_0(a: &Obj, b: &Obj) -> u8 {
    PtrOps.eq(a, b) as u8
}

/// `hash a := hash64 (ptrAddrUnsafe a).toUInt64` (`Lean.instHashablePtr._redArg._lam_0`).
pub fn inst_hashable_ptr_lam_0(a: &Obj) -> u64 {
    PtrOps.hash(a)
}

/// `Lean.instBEqPtr._redArg`.
pub fn inst_beq_ptr_red_arg() -> Obj {
    static INST: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_beq_ptr_lam_0_pap()));
    INST.get().clone()
}

/// `Lean.instBEqPtr`.
pub fn inst_beq_ptr() -> lean_types::init::prelude::BEq<Obj> {
    lean_obj::Value::from_obj(inst_beq_ptr_red_arg())
}

/// `Lean.instHashablePtr._redArg`.
pub fn inst_hashable_ptr_red_arg() -> Obj {
    static INST: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_hashable_ptr_lam_0_pap()));
    INST.get().clone()
}

/// `Lean.instHashablePtr`.
pub fn inst_hashable_ptr() -> lean_types::init::prelude::Hashable<Obj> {
    lean_obj::Value::from_obj(inst_hashable_ptr_red_arg())
}

/// `Lean.PtrSet.insert._redArg`.
pub fn ptr_set_insert_red_arg(s: Obj, a: Obj) -> Obj {
    ptr_set_insert(s, a)
}

/// `Lean.PtrSet.contains._redArg`.
pub fn ptr_set_contains_red_arg(s: &Obj, a: Obj) -> u8 {
    ptr_set_contains(s, a) as u8
}

/// `Lean.PtrMap.insert._redArg`.
pub fn ptr_map_insert_red_arg(s: Obj, a: Obj, b: Obj) -> Obj {
    ptr_map_insert(s, a, b)
}

/// `Lean.PtrMap.contains._redArg`.
pub fn ptr_map_contains_red_arg(s: &Obj, a: Obj) -> u8 {
    ptr_map_contains(s, a) as u8
}

/// `Lean.PtrMap.find?._redArg`.
pub fn ptr_map_find_q_red_arg(s: &Obj, a: Obj) -> Obj {
    lean_obj::Value::into_obj(ptr_map_find_q(s, a))
}
