//! Hashing. Ported from `src/runtime/hash.cpp` and `src/runtime/hash.h` (Lean 4, Apache 2.0).
//! Hash values are observable (hash map iteration order), so they must match Lean bit for bit.

use crate::abi;

/// MurmurHash2, 64-bit version (MurmurHash64A), by Austin Appleby.
pub fn hash_str(data: &[u8], seed: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    const R: u32 = 47;
    let len = data.len();
    let mut h = seed ^ (len as u64).wrapping_mul(M);
    let mut chunks = data.chunks_exact(8);
    for c in &mut chunks {
        let mut k = u64::from_le_bytes(c.try_into().unwrap());
        k = k.wrapping_mul(M);
        k ^= k >> R;
        k = k.wrapping_mul(M);
        h ^= k;
        h = h.wrapping_mul(M);
    }
    let rest = chunks.remainder();
    if !rest.is_empty() {
        for (i, &b) in rest.iter().enumerate().rev() {
            h ^= (b as u64) << (8 * i);
        }
        h = h.wrapping_mul(M);
    }
    h ^= h >> R;
    h = h.wrapping_mul(M);
    h ^= h >> R;
    h
}

/// `lean::hash(h, k)`; note the `k ^= m` (not `*=`), as in Lean.
pub fn hash(mut h: u64, mut k: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    k = k.wrapping_mul(M);
    k ^= k >> 47;
    k ^= M;
    h ^= k;
    h.wrapping_mul(M)
}

#[abi]
pub extern "C-unwind" fn lean_uint64_mix_hash(a1: u64, a2: u64) -> u64 {
    hash(a1, a2)
}
