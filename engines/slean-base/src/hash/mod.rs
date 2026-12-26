//! The hash functions slean shares, one copy each.
//!
//! - Lean's own: [`mix_hash`] (`mixHash`, `lean_uint64_mix_hash`), [`mix_hash32`] (`mixHash32`) and [`murmur64a`] /
//!   [`string_hash`] (`String.hash`, `lean_string_hash`). Lean programs observe them (a hash map's

//!   iteration order, a name's cached hash in an `.olean`), so they match Lean bit for bit (spec
//!   001 FR7 and FR3). Ported from `src/runtime/hash.h` and `src/runtime/hash.cpp` (Lean 4,
//!   Apache 2.0).
//! - [`digest`] and [`digest_of`]: BLAKE3's 256 bits. Whatever stands for contents, so that something is believed of
//!   them without another look (a file's, a cache entry's name, what a seal says), is this, whole (spec 006 FR18).
//! - [`fnv1a`] and [`fold`]: 64 bits, quick, for tables that compare what they find, and for keys computed at compile
//!   time. Somebody who wants to finds two contents with one of them.
//! - [`table`]: what every other table in memory goes by.
//!
//! All but the digests are `const`, so tables built at compile time (names' hashes, the builtin
//! registry's keys) use the same code as the runtime.

#![forbid(unsafe_code)]

pub mod table;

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

/// `mixHash32 h k` (`lean_uint32_mix_hash` in lean.h, new in v4.37): the block step of MurmurHash3_x86_32 with
/// `k ^= k >> 15` in place of its rotation. `Expr.data` hashes applications, binders, `let`, `mdata` and projections
/// with it.
#[inline(always)]
pub const fn mix_hash32(mut h: u32, mut k: u32) -> u32 {
    k = k.wrapping_mul(0xcc9e_2d51);
    k ^= k >> 15;
    k = k.wrapping_mul(0x1b87_3593);
    h ^= k;
    h = h.rotate_left(13);
    h.wrapping_mul(5).wrapping_add(0xe654_6b64)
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
/// And its multiplier.
const FNV1A_PRIME: u64 = 0x0000_0100_0000_01b3;

/// 64-bit FNV-1a of `bytes`, continuing from `h` ([`FNV1A_OFFSET`] to start): hashing `a` then
/// `b` is hashing their concatenation.
#[inline]
pub const fn fnv1a(mut h: u64, bytes: &[u8]) -> u64 {
    let mut i = 0;
    while i < bytes.len() {
        h = (h ^ bytes[i] as u64).wrapping_mul(FNV1A_PRIME);
        i += 1;
    }
    h
}

/// One more word `w` in a table's quick hash `h` ([`FNV1A_OFFSET`] to start): FNV's step, a word at a time.
#[inline]
pub const fn fold(h: u64, w: u64) -> u64 {
    (h ^ w).wrapping_mul(FNV1A_PRIME).rotate_left(29)
}

/// What stands for contents: BLAKE3's 256 bits of them.
pub type Digest = [u8; 32];

/// `digest` in hexadecimal.
pub fn hex(digest: &Digest) -> String {
    blake3::Hash::from_bytes(*digest).to_hex().to_string()
}

/// Whether `s` is a number of `digits` digits as [`hex`] writes one.
pub fn is_hex(s: &str, digits: usize) -> bool {
    let digit = |b: u8| matches!(b, b'0'..=b'9' | b'a'..=b'f');
    s.len() == digits && s.bytes().all(digit)
}

/// The [`Digest`] of `bytes`.
pub fn digest(bytes: &[u8]) -> Digest {
    cut(bytes, LEAF)
}

/// [`digest`] of `bytes` by the calling thread alone, with little of its stack and nothing from the heap: for a signal handler.
pub fn digest_alone(bytes: &[u8]) -> Digest {
    let mut h = blake3::Hasher::new();
    bytes.chunks(1 << 16).for_each(|piece| {
        h.update(piece);
    });
    *h.finalize().as_bytes()
}

/// The [`Digest`] of `parts`, one after the other.
pub fn digest_parts(parts: &[&[u8]]) -> Digest {
    let mut h = blake3::Hasher::new();
    parts.iter().for_each(|part| {
        h.update(part);
    });
    *h.finalize().as_bytes()
}

/// How long `file` is and the [`Digest`] of what it holds, read from its start to its end.
pub fn digest_of(mut file: &std::fs::File) -> std::io::Result<(u64, Digest)> {
    use std::io::{ErrorKind, Read as _, Seek as _};
    file.rewind()?;
    let mut h = blake3::Hasher::new();
    let most = file.metadata()?.len().clamp(1, 1 << 20);
    let mut piece = vec![0; most as usize];
    let mut size = 0;
    loop {
        match file.read(&mut piece) {
            Ok(0) => return Ok((size, *h.finalize().as_bytes())),
            Ok(n) => {
                h.update(&piece[..n]);
                size += n as u64;
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
}

/// The most bytes [`digest`] hashes on one thread: past it, the two subtrees
/// BLAKE3's tree splits them into are hashed side by side (the left one on a helper the process's
/// thread budget lends, spec 010 FR58, else after the right one), down to subtrees of at most
/// this many bytes, and their chaining values merged (`blake3::hazmat`): the same hash, a
/// package pack's 2.4 GB expression section in a tenth of the time.
const LEAF: usize = 64 << 20;

/// [`digest`] with subtrees of at most `leaf` bytes hashed on one thread.
fn cut(bytes: &[u8], leaf: usize) -> Digest {
    use blake3::hazmat::{Mode, left_subtree_len, merge_subtrees_root};
    if bytes.len() <= leaf.max(blake3::CHUNK_LEN) {
        return *blake3::hash(bytes).as_bytes();
    }
    let split = left_subtree_len(bytes.len() as u64);
    let (l, r) = bytes.split_at(split as usize);
    let (lcv, rcv) = subtrees((l, 0), (r, split), leaf);
    *merge_subtrees_root(&lcv, &rcv, Mode::Hash).as_bytes()
}

/// The chaining values of two sibling subtrees (each its bytes and their offset in the input),
/// the left one on a helper the process's thread budget lends if it has one.
fn subtrees(
    l: (&[u8], u64),
    r: (&[u8], u64),
    leaf: usize,
) -> (blake3::hazmat::ChainingValue, blake3::hazmat::ChainingValue) {
    crate::concurrency::join(|| subtree(l.0, l.1, leaf), || subtree(r.0, r.1, leaf))
}

/// The chaining value of the subtree `bytes`, at offset `at` of the input.
fn subtree(bytes: &[u8], at: u64, leaf: usize) -> blake3::hazmat::ChainingValue {
    use blake3::hazmat::{HasherExt as _, Mode, left_subtree_len, merge_subtrees_non_root};
    if bytes.len() <= leaf.max(blake3::CHUNK_LEN) {
        return blake3::Hasher::new()
            .set_input_offset(at)
            .update(bytes)
            .finalize_non_root();
    }
    let split = left_subtree_len(bytes.len() as u64);
    let (l, r) = bytes.split_at(split as usize);
    let (lcv, rcv) = subtrees((l, at), (r, at + split), leaf);
    merge_subtrees_non_root(&lcv, &rcv, Mode::Hash)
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

    /// spec 017 FR52: a digest is BLAKE3's of the whole, however its subtrees are cut for threads, and from a file or in
    /// parts as from memory.
    #[test]
    fn a_digest_is_blake3_however_it_is_cut() {
        let bytes: Vec<u8> = (0..300_000u32)
            .map(|i| i.wrapping_mul(2_654_435_761) as u8)
            .collect();
        for len in [
            0, 1, 1023, 1024, 1025, 2048, 2049, 3072, 5000, 65_536, 100_001, 300_000,
        ] {
            let b = &bytes[..len];
            let want = *blake3::hash(b).as_bytes();
            for leaf in [1, 1024, 2048, 4096, 50_000, LEAF] {
                assert_eq!(cut(b, leaf), want, "{len} bytes, leaf {leaf}");
            }
            let (x, y) = b.split_at(len / 3);
            assert_eq!(digest_parts(&[x, y]), want);
        }
        let path = std::env::temp_dir().join(format!("slean-digest-{}", std::process::id()));
        std::fs::write(&path, &bytes).unwrap();
        let file = std::fs::File::open(&path).unwrap();
        let whole = (bytes.len() as u64, digest(&bytes));
        // (from its start, wherever it was read to)
        for _ in 0..2 {
            assert_eq!(digest_of(&file).unwrap(), whole);
        }
        std::fs::remove_file(&path).unwrap();
    }
}
