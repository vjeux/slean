//! Port of Lean v4.36.0's `src/Lean/Util/PtrSet.lean` (Copyright Leonardo de Moura, Apache 2.0):
//! hash sets and maps of objects keyed by their address (`Ptr α`, represented as the object
//! itself). The `Hashable`/`BEq` instances of `Ptr α` hash and compare addresses; the operations do
//! the same.

use lean_obj::{Nat, Obj};
use lean_types::prelude::*;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;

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

/// A capacity that fits no machine word is one no memory holds (`bucket_count` ends the process).
fn capacity(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `Lean.mkPtrSet capacity`: `Std.HashSet.emptyWithCapacity capacity`.
#[lean_obj::lean_export("Lean.mkPtrSet", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn mk_ptr_set(capacity_: &Nat) -> Obj {
    raw::empty(capacity(capacity_))
}

/// `Lean.PtrSet.insert s a`: `Std.HashSet.insert` (the stored element kept when present).
#[lean_obj::lean_export("Lean.PtrSet.insert", erased = [0])]
pub fn ptr_set_insert(s: Obj, a: Obj) -> Obj {
    raw::insert(&PtrOps, s, a, Obj::boxed(0), false)
}

/// `Lean.PtrSet.contains s a`.
#[lean_obj::lean_export("Lean.PtrSet.contains", erased = [0], boxed)]
pub fn ptr_set_contains(s: &Obj, a: Obj) -> bool {
    raw::find_entry(&PtrOps, s, &a).is_some()
}

/// `Lean.mkPtrMap capacity`: `Std.HashMap.emptyWithCapacity capacity`.
#[lean_obj::lean_export("Lean.mkPtrMap", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn mk_ptr_map(capacity_: &Nat) -> Obj {
    raw::empty(capacity(capacity_))
}

/// `Lean.PtrMap.insert s a b`: `Std.HashMap.insert` (an existing entry replaced).
#[lean_obj::lean_export("Lean.PtrMap.insert", erased = [0, 1])]
pub fn ptr_map_insert(s: Obj, a: Obj, b: Obj) -> Obj {
    raw::insert(&PtrOps, s, a, b, true)
}

/// `Lean.PtrMap.contains s a`.
#[lean_obj::lean_export("Lean.PtrMap.contains", erased = [0, 1], boxed)]
pub fn ptr_map_contains(s: &Obj, a: Obj) -> bool {
    raw::find_entry(&PtrOps, s, &a).is_some()
}

/// `Lean.PtrMap.find? s a`: `Std.HashMap.get?`.
#[lean_obj::lean_export("Lean.PtrMap.find?", erased = [0, 1], boxed)]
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
#[lean_obj::lean_export("Lean.instBEqPtr._redArg._lam_0", boxed)]
pub fn inst_beq_ptr_lam_0(a: &Obj, b: &Obj) -> u8 {
    PtrOps.eq(a, b) as u8
}

/// `hash a := hash64 (ptrAddrUnsafe a).toUInt64` (`Lean.instHashablePtr._redArg._lam_0`).
#[lean_obj::lean_export("Lean.instHashablePtr._redArg._lam_0", boxed)]
pub fn inst_hashable_ptr_lam_0(a: &Obj) -> u64 {
    PtrOps.hash(a)
}

/// `Lean.instBEqPtr._redArg`.
#[lean_obj::lean_export("Lean.instBEqPtr._redArg", world, boxed)]
pub fn inst_beq_ptr_red_arg() -> Obj {
    static INST: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_beq_ptr_lam_0_pap()));
    INST.get().clone()
}

/// `Lean.instBEqPtr`.
#[lean_obj::lean_export("Lean.instBEqPtr", erased = [0])]
pub fn inst_beq_ptr() -> lean_types::init::prelude::BEq<Obj> {
    lean_obj::Value::from_obj(inst_beq_ptr_red_arg())
}

/// `Lean.instHashablePtr._redArg`.
#[lean_obj::lean_export("Lean.instHashablePtr._redArg", world, boxed)]
pub fn inst_hashable_ptr_red_arg() -> Obj {
    static INST: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_hashable_ptr_lam_0_pap()));
    INST.get().clone()
}

/// `Lean.instHashablePtr`.
#[lean_obj::lean_export("Lean.instHashablePtr", erased = [0])]
pub fn inst_hashable_ptr() -> lean_types::init::prelude::Hashable<Obj> {
    lean_obj::Value::from_obj(inst_hashable_ptr_red_arg())
}

/// `Lean.PtrSet.insert._redArg`.
#[lean_obj::lean_export("Lean.PtrSet.insert._redArg")]
pub fn ptr_set_insert_red_arg(s: Obj, a: Obj) -> Obj {
    ptr_set_insert(s, a)
}

/// `Lean.PtrSet.contains._redArg`.
#[lean_obj::lean_export("Lean.PtrSet.contains._redArg", boxed)]
pub fn ptr_set_contains_red_arg(s: &Obj, a: Obj) -> u8 {
    ptr_set_contains(s, a) as u8
}

/// `Lean.PtrMap.insert._redArg`.
#[lean_obj::lean_export("Lean.PtrMap.insert._redArg")]
pub fn ptr_map_insert_red_arg(s: Obj, a: Obj, b: Obj) -> Obj {
    ptr_map_insert(s, a, b)
}

/// `Lean.PtrMap.contains._redArg`.
#[lean_obj::lean_export("Lean.PtrMap.contains._redArg", boxed)]
pub fn ptr_map_contains_red_arg(s: &Obj, a: Obj) -> u8 {
    ptr_map_contains(s, a) as u8
}

/// `Lean.PtrMap.find?._redArg`.
#[lean_obj::lean_export("Lean.PtrMap.find?._redArg", boxed)]
pub fn ptr_map_find_q_red_arg(s: &Obj, a: Obj) -> Obj {
    lean_obj::Value::into_obj(ptr_map_find_q(s, a))
}
