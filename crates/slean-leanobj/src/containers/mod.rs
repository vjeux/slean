//! Lean's containers on Lean objects, as Lean's compiler specializes them into the modules that
//! use them: `Std.HashMap`/`Std.HashSet` ([`hash_map`]), `Array.qsort` ([`array`]) and
//! `Lean.PersistentHashMap` ([`phash_map`]). Each operation allocates and reuses cells exactly
//! where the compiled specialization does (heartbeats count small allocations; PORTING.md, "Write
//! from the Lean source"), so ports of modules that use these containers stay heartbeat-exact.
//!
//! A specialization's key type enters through [`KeyOps`] (its `Hashable` and `BEq` as compiled:
//! inlined into the specialization, so calling them allocates nothing). Cells follow
//! [`crate::compiled`]'s `take`/`build`/`free`.
//!
//! Kernel track (the Grind port); used by olean/db's port of `Lean.Data.PersistentHashMap` and
//! by the elaborator core's ports (agreed layout).

pub mod array;
pub mod hash_map;
pub mod phash_map;

use slean_rt::lean::*;

/// How a specialization hashes and compares its keys (`Hashable`, `BEq`); both borrow.
pub struct KeyOps {
    pub hash: unsafe fn(*mut lean_object) -> u64,
    pub eq: unsafe fn(*mut lean_object, *mut lean_object) -> bool,
}

unsafe fn nat_hash(k: *mut lean_object) -> u64 {
    unsafe { lean_uint64_of_nat(k) }
}

unsafe fn nat_eq(a: *mut lean_object, b: *mut lean_object) -> bool {
    unsafe { lean_nat_dec_eq(a, b) != 0 }
}

/// `Nat` keys: `hash n = UInt64.ofNat n`, `==` is `Nat.decEq`.
pub const NAT: KeyOps = KeyOps {
    hash: nat_hash,
    eq: nat_eq,
};

/// `Name.hash`, as compiled code inlines it: 1723 for `anonymous`, else the hash cached in the
/// `Name.str`/`Name.num` cell.
///
/// # Safety
/// `n` is a `Name`.
pub unsafe fn name_hash(n: *mut lean_object) -> u64 {
    unsafe {
        if lean_is_scalar(n) {
            1723
        } else {
            lean_ctor_get_uint64(n, (2 * size_of::<*mut lean_object>()) as u32)
        }
    }
}

unsafe fn name_eq(a: *mut lean_object, b: *mut lean_object) -> bool {
    unsafe { lean_name_eq(a, b) != 0 }
}

/// `Name` keys. Not for `MVarId`, `FVarId` or `LMVarId`, whose derived `Hashable` differs: see
/// [`MVAR_ID`].
pub const NAME: KeyOps = KeyOps {
    hash: name_hash,
    eq: name_eq,
};

/// The derived `Hashable` of a structure of one `Name` (`MVarId`, `FVarId`, `LMVarId`, represented
/// by the name): `mixHash 0 (hash name)`, as compiled `l_Lean_instHashableMVarId_hash` computes it
/// (8934034000889494153 for `anonymous`).
///
/// # Safety
/// `n` is a `Name`.
pub unsafe fn name_struct_hash(n: *mut lean_object) -> u64 {
    lean_uint64_mix_hash(0, unsafe { name_hash(n) })
}

/// `MVarId` keys (`deriving BEq, Hashable` over its `Name`).
pub const MVAR_ID: KeyOps = KeyOps {
    hash: name_struct_hash,
    eq: name_eq,
};

/// `FVarId` keys (same derived instances as [`MVAR_ID`]).
pub const FVAR_ID: KeyOps = MVAR_ID;

/// `LMVarId` (`LevelMVarId`) keys (same derived instances as [`MVAR_ID`]).
pub const LMVAR_ID: KeyOps = MVAR_ID;

#[cfg(test)]
mod tests {
    #[test]
    fn mvar_id_hash_of_anonymous() {
        // Compiled `l_Lean_instHashableMVarId_hash`'s constant for `anonymous`.
        assert_eq!(
            unsafe { super::name_struct_hash(slean_rt::lean::lean_box(0)) },
            8934034000889494153
        );
    }
}
