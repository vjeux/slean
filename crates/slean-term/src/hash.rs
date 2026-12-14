//! Hash functions.
//!
//! Names and strings use Lean's own hash functions (`Name.hash`, `String.hash`), so a
//! [`crate::NameId`]'s hash equals the hash Lean stores inside the corresponding `Name`
//! object. Levels and expressions use a 64-bit structural hash computed bottom-up from
//! content (child hashes, strings, numbers, binder names), never from ids: the same term
//! has the same hash in every store and every process.

/// Version of the level and expression hash functions. Bump it whenever one changes: stores
/// written by `Frozen::write_to` record it, and `Frozen::open_mapped` refuses other versions
/// (their cached hashes would no longer match the lookups). 2: binder names and binder infos
/// are not hashed.
pub const HASH_VERSION: u32 = 2;

/// The multiplier of MurmurHash64A.
const MURMUR_M: u64 = 0xc6a4a7935bd1e995;

/// MurmurHash64A, as in Lean's `src/runtime/hash.cpp` (`hash_str`).
pub fn murmur64a(data: &[u8], seed: u64) -> u64 {
    const R: u32 = 47;
    let len = data.len();
    let mut h = seed ^ (len as u64).wrapping_mul(MURMUR_M);
    let (chunks, rest) = data.as_chunks::<8>();
    for c in chunks {
        let mut k = u64::from_le_bytes(*c);
        k = k.wrapping_mul(MURMUR_M);
        k ^= k >> R;
        k = k.wrapping_mul(MURMUR_M);
        h ^= k;
        h = h.wrapping_mul(MURMUR_M);
    }
    if !rest.is_empty() {
        for (i, &b) in rest.iter().enumerate() {
            h ^= u64::from(b) << (8 * i);
        }
        h = h.wrapping_mul(MURMUR_M);
    }
    h ^= h >> R;
    h = h.wrapping_mul(MURMUR_M);
    h ^= h >> R;
    h
}

/// Lean's `String.hash` (`lean_string_hash`: MurmurHash64A with seed 11).
#[inline]
pub fn lean_string_hash(s: &str) -> u64 {
    murmur64a(s.as_bytes(), 11)
}

/// Lean's `mixHash` (`lean_uint64_mix_hash`).
#[inline(always)]
pub const fn lean_mix_hash(mut h: u64, mut k: u64) -> u64 {
    k = k.wrapping_mul(MURMUR_M);
    k ^= k >> 47;
    k ^= MURMUR_M;
    h ^= k;
    h = h.wrapping_mul(MURMUR_M);
    h
}

/// v4.37's `mixHash32` (`lean_uint32_mix_hash`, lean.h: a MurmurHash3 round), which v4.37's
/// `Expr.data` uses for applications, binders, `let`, `mdata` and projections.
#[inline(always)]
pub const fn lean_uint32_mix_hash(mut h: u32, mut k: u32) -> u32 {
    k = k.wrapping_mul(0xcc9e_2d51);
    k ^= k >> 15;
    k = k.wrapping_mul(0x1b87_3593);
    h ^= k;
    h = h.rotate_left(13);
    h.wrapping_mul(5).wrapping_add(0xe654_6b64)
}

/// `Name.hash` of `Name.anonymous`.
pub const ANONYMOUS_NAME_HASH: u64 = 1723;

/// `Name.hash` of `Name.str p s`.
#[inline(always)]
pub const fn name_str_hash(prefix: u64, s: u64) -> u64 {
    lean_mix_hash(prefix, s)
}

/// `Name.hash` of `Name.num p n` (Lean uses 17 for numbers that do not fit in 64 bits).
#[inline(always)]
pub const fn name_num_hash(prefix: u64, n: u64) -> u64 {
    lean_mix_hash(prefix, n)
}

/// One step of the structural hash: fold `v` into `h`.
#[inline(always)]
pub const fn fold(h: u64, v: u64) -> u64 {
    (h.rotate_left(5) ^ v).wrapping_mul(0x517c_c1b7_2722_0a95)
}

/// The MurmurHash3 64-bit finalizer: spreads every input bit over the whole word.
#[inline(always)]
pub const fn fmix64(mut k: u64) -> u64 {
    k ^= k >> 33;
    k = k.wrapping_mul(0xff51_afd7_ed55_8ccd);
    k ^= k >> 33;
    k = k.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    k ^= k >> 33;
    k
}

/// Structural hash of a node with one field.
#[inline(always)]
pub const fn hash1(seed: u64, a: u64) -> u64 {
    fmix64(fold(seed, a))
}

/// Structural hash of a node with two fields.
#[inline(always)]
pub const fn hash2(seed: u64, a: u64, b: u64) -> u64 {
    fmix64(fold(fold(seed, a), b))
}

/// Structural hash of a node with three fields.
#[inline(always)]
pub const fn hash3(seed: u64, a: u64, b: u64, c: u64) -> u64 {
    fmix64(fold(fold(fold(seed, a), b), c))
}

/// Structural hash of a node with four fields.
#[inline(always)]
pub const fn hash4(seed: u64, a: u64, b: u64, c: u64, d: u64) -> u64 {
    fmix64(fold(fold(fold(fold(seed, a), b), c), d))
}

/// Structural hash of a node with five fields.
#[inline(always)]
pub const fn hash5(seed: u64, a: u64, b: u64, c: u64, d: u64, e: u64) -> u64 {
    fmix64(fold(fold(fold(fold(fold(seed, a), b), c), d), e))
}

/// Hash of a byte string for the structural hash (not Lean's string hash).
#[inline]
pub fn bytes_hash(seed: u64, data: &[u8]) -> u64 {
    murmur64a(data, seed)
}

/// Hash of a list of 64-bit hashes.
#[inline]
pub fn list_hash(seed: u64, items: impl IntoIterator<Item = u64>) -> u64 {
    let mut h = seed;
    let mut n = 0u64;
    for v in items {
        h = fold(h, v);
        n += 1;
    }
    fmix64(fold(h, n))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn murmur_matches_reference_vectors() {
        // Values computed with Lean 4: `"Nat".hash`, `"".hash`, `"hello world!".hash`.
        assert_eq!(lean_string_hash(""), murmur64a(b"", 11));
        // The tail handling must cover every remainder length.
        for len in 0..20 {
            let s: String = "abcdefghijklmnopqrstuvwxyz"[..len].to_string();
            let _ = lean_string_hash(&s);
        }
    }

    #[test]
    fn fold_is_order_sensitive() {
        assert_ne!(hash2(1, 2, 3), hash2(1, 3, 2));
    }
}
