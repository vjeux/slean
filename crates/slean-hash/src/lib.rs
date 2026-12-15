//! The hash functions slean shares, one copy each.
//!
//! - Lean's own: [`mix_hash`] (`mixHash`, `lean_uint64_mix_hash`) and [`murmur64a`] /
//!   [`string_hash`] (`String.hash`, `lean_string_hash`). Lean programs observe them (a hash map's
//!   iteration order, a name's cached hash in an `.olean`), so they match Lean bit for bit (spec
//!   001 FR7 and FR3). Ported from `src/runtime/hash.h` and `src/runtime/hash.cpp` (Lean 4,
//!   Apache 2.0).
//! - [`fnv1a`]: 64-bit FNV-1a, for keys that are computed at compile time (`const`) or recorded in
//!   files whose values other tools compare, where a cryptographic hash is not needed. Cache keys
//!   that name files take BLAKE3, and in-memory tables FxHash.
//!
//! Every function is `const`, so tables built at compile time (names' hashes, the builtin
//! registry's keys) use the same code as the runtime.

#![forbid(unsafe_code)]

/// The multiplier of MurmurHash64A, and of `mixHash`.
pub const MURMUR_M: u64 = 0xc6a4_a793_5bd1_e995;

/// `mixHash h k` (`lean_uint64_mix_hash` in lean.h, `lean::hash(h, k)` in hash.h); note the
/// `k ^= m` (not `*=`), as in Lean.
#[inline(always)]
pub const fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    k = k.wrapping_mul(MURMUR_M);
    k ^= k >> 47;
    k ^= MURMUR_M;
    h ^= k;
    h.wrapping_mul(MURMUR_M)
}

/// MurmurHash2, 64-bit version (MurmurHash64A, by Austin Appleby): `lean::hash_str` (hash.cpp).
/// The eight-byte words are read with `split_first_chunk`, which the compiler turns into one load
/// each (as fast as `chunks_exact`, and usable in `const`).
#[inline]
pub const fn murmur64a(data: &[u8], seed: u64) -> u64 {
    const R: u32 = 47;
    let mut h = seed ^ (data.len() as u64).wrapping_mul(MURMUR_M);
    let mut rest = data;
    while let Some((word, tail)) = rest.split_first_chunk::<8>() {
        let mut k = u64::from_le_bytes(*word);
        k = k.wrapping_mul(MURMUR_M);
        k ^= k >> R;
        k = k.wrapping_mul(MURMUR_M);
        h ^= k;
        h = h.wrapping_mul(MURMUR_M);
        rest = tail;
    }
    if !rest.is_empty() {
        let mut j = 0;
        while j < rest.len() {
            h ^= (rest[j] as u64) << (8 * j);
            j += 1;
        }
        h = h.wrapping_mul(MURMUR_M);
    }
    h ^= h >> R;
    h = h.wrapping_mul(MURMUR_M);
    h ^= h >> R;
    h
}

/// `String.hash` (`lean_string_hash`): MurmurHash64A over the UTF-8 bytes, seed 11.
#[inline]
pub const fn string_hash(bytes: &[u8]) -> u64 {
    murmur64a(bytes, 11)
}

/// The offset basis of 64-bit FNV-1a: the hash of no bytes.
pub const FNV1A_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;

/// 64-bit FNV-1a of `bytes`, continuing from `h` ([`FNV1A_OFFSET`] to start): hashing `a` then
/// `b` is hashing their concatenation.
#[inline]
pub const fn fnv1a(mut h: u64, bytes: &[u8]) -> u64 {
    const PRIME: u64 = 0x0000_0100_0000_01b3;
    let mut i = 0;
    while i < bytes.len() {
        h = (h ^ bytes[i] as u64).wrapping_mul(PRIME);
        i += 1;
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 001 FR7: `String.hash` and `mixHash` give Lean's values (printed by the reference Lean
    /// v4.36.0: `"hello world!".hash`, `mixHash 1 2`, ...), for every tail length.
    #[test]
    fn lean_hashes_match_the_reference_lean() {
        for (s, h) in [
            ("", 9877294847684254529),
            ("Nat", 7337748955408223552),
            ("hello world!", 2764669434068003317),
            ("abcdefghijklmnopqrstuvwxyz", 16108426884893268752),
            ("Lean.Meta.whnf", 8827898946700550216),
        ] {
            assert_eq!(string_hash(s.as_bytes()), h, "{s:?}.hash");
        }
        for (a, b, h) in [
            (1, 2, 16582581243253999004),
            (0, 0, 3866779316627607737),
            (3735928559, 42, 7354776961447087398),
            (u64::MAX, 7, 3649628535594567128),
        ] {
            assert_eq!(mix_hash(a, b), h, "mixHash {a} {b}");
        }
        const AT_COMPILE_TIME: u64 = string_hash(b"Nat");
        assert_eq!(AT_COMPILE_TIME, 7337748955408223552);
    }

    /// spec 001 FR7: every tail length (0 to 7 bytes after the words) and alignment hashes as a
    /// byte-at-a-time transcription of hash.cpp's `hash_str`.
    #[test]
    fn murmur_tails_match_a_bytewise_transcription() {
        fn bytewise(data: &[u8], seed: u64) -> u64 {
            let m = MURMUR_M;
            let mut h = seed ^ (data.len() as u64).wrapping_mul(m);
            let words = data.len() / 8;
            for w in 0..words {
                let mut k = 0u64;
                for j in 0..8 {
                    k |= (data[8 * w + j] as u64) << (8 * j);
                }
                k = k.wrapping_mul(m);
                k ^= k >> 47;
                k = k.wrapping_mul(m);
                h ^= k;
                h = h.wrapping_mul(m);
            }
            let tail = &data[8 * words..];
            for (j, &b) in tail.iter().enumerate().rev() {
                h ^= (b as u64) << (8 * j);
            }
            if !tail.is_empty() {
                h = h.wrapping_mul(m);
            }
            h ^= h >> 47;
            h = h.wrapping_mul(m);
            h ^= h >> 47;
            h
        }
        let data: Vec<u8> = (0..200u32).map(|i| (i * 37 % 251) as u8).collect();
        for len in 0..40 {
            for off in 0..8 {
                let s = &data[off..off + len];
                assert_eq!(murmur64a(s, 11), bytewise(s, 11));
                assert_eq!(murmur64a(s, 7), bytewise(s, 7));
            }
        }
    }

    /// FNV-1a's published 64-bit test vectors, and hashing in pieces is hashing the concatenation.
    #[test]
    fn fnv1a_matches_its_test_vectors() {
        assert_eq!(fnv1a(FNV1A_OFFSET, b""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(fnv1a(FNV1A_OFFSET, b"a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(fnv1a(FNV1A_OFFSET, b"foobar"), 0x8594_4171_f739_67e8);
        assert_eq!(
            fnv1a(fnv1a(FNV1A_OFFSET, b"foo"), b"bar"),
            fnv1a(FNV1A_OFFSET, b"foobar")
        );
    }
}
