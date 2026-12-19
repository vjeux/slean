//! Hashing. Ported from `src/runtime/hash.cpp` and `src/runtime/hash.h` (Lean 4, Apache 2.0).
//! Hash values are observable (hash map iteration order), so they must match Lean bit for bit.

use crate::abi;

/// MurmurHash2, 64-bit version (MurmurHash64A), by Austin Appleby (`lean::hash_str`), and
/// `lean::hash(h, k)` (`mixHash`; note the `k ^= m`, not `*=`, as in Lean): the workspace's one
/// copy of each, in slean-hash.
pub use slean_base::hash::{mix_hash as hash, murmur64a as hash_str};

#[abi]
pub extern "C-unwind" fn lean_uint64_mix_hash(a1: u64, a2: u64) -> u64 {
    hash(a1, a2)
}
