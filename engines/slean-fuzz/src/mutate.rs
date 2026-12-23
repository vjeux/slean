//! Deterministic mutations of a seed: the edits that break binary formats. Bits and bytes
//! changed; aligned words set to boundary values (zero, all ones, the signed extremes, the sizes
//! around 2^31 and 2^32 where counts and lengths overflow, the input's own length); words copied
//! from elsewhere in the input, as plausible offsets and pointers, and moved by a word or a byte;
//! truncations, and chunks deleted, duplicated, swapped, zeroed or filled.

use slean_base::random::Random;

/// A number for `s`, to give each target its own sequence.
pub fn hash(s: &str) -> u64 {
    slean_base::hash::fnv1a(slean_base::hash::FNV1A_OFFSET, s.as_bytes())
}

/// Boundary values for a 64-bit word.
const WORDS: [u64; 15] = [
    0,
    1,
    2,
    7,
    8,
    0xff,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    i64::MAX as u64,
    1 << 63,
    u64::MAX,
    u64::MAX - 7,
    0x7f00_0000_0000,
];

/// Boundary values for a 32-bit word.
const HALVES: [u32; 9] = [
    0,
    1,
    0xff,
    0xffff,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_fffe,
    0xffff_ffff,
    0x10_0000,
];

/// The seed `seed` with 1 to 4 of the edits applied.
pub fn mutate(rng: &mut Random, seed: &[u8]) -> Vec<u8> {
    let mut b = seed.to_vec();
    for _ in 0..1 + rng.below(4) {
        edit(rng, &mut b);
    }
    b
}

fn get64(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}

fn put64(b: &mut [u8], i: usize, v: u64) {
    b[i..i + 8].copy_from_slice(&v.to_le_bytes());
}

fn edit(rng: &mut Random, b: &mut Vec<u8>) {
    let len = b.len();
    match rng.below(13) {
        // A bit, or a byte set to a boundary value.
        0 if len > 0 => {
            let i = rng.below(len);
            b[i] ^= 1 << rng.below(8);
        }
        1 if len > 0 => {
            let i = rng.below(len);
            b[i] = [0, 1, 0x7f, 0x80, 0xfe, 0xff][rng.below(6)];
        }
        // An aligned word set to a boundary value, or to a length around the input's.
        2 if len >= 8 => {
            let i = rng.below(len / 8) * 8;
            let v = if rng.chance(1, 4) {
                (len as u64)
                    .wrapping_add(rng.below(33) as u64)
                    .wrapping_sub(16)
            } else {
                WORDS[rng.below(WORDS.len())]
            };
            put64(b, i, v);
        }
        3 if len >= 4 => {
            let i = rng.below(len / 4) * 4;
            let v = HALVES[rng.below(HALVES.len())];
            b[i..i + 4].copy_from_slice(&v.to_le_bytes());
        }
        // A word copied from elsewhere: a plausible pointer, offset or count, maybe moved by a
        // word, a byte or a page.
        4 if len >= 16 => {
            let (src, dst) = (rng.below(len / 8) * 8, rng.below(len / 8) * 8);
            let d: i64 = [0, 0, 8, -8, 16, 1, -1, 4096][rng.below(8)];
            let v = get64(b, src).wrapping_add(d as u64);
            put64(b, dst, v);
        }
        // Cut short, half the time on a word boundary.
        5 => {
            let mut n = rng.below(len + 1);
            if rng.chance(1, 2) {
                n -= n % 8;
            }
            b.truncate(n);
        }
        // A chunk deleted, duplicated in place, or copied over another.
        6 if len > 1 => {
            let i = rng.below(len);
            let n = 1 + rng.below((len - i).min(64));
            b.drain(i..i + n);
        }
        7 if len > 1 && len < 1 << 24 => {
            let i = rng.below(len);
            let n = 1 + rng.below((len - i).min(256));
            let chunk = b[i..i + n].to_vec();
            let at = rng.below(len + 1);
            b.splice(at..at, chunk);
        }
        8 if len >= 16 => {
            let (x, y) = (rng.below(len / 8) * 8, rng.below(len / 8) * 8);
            let (vx, vy) = (get64(b, x), get64(b, y));
            put64(b, x, vy);
            put64(b, y, vx);
        }
        // Bytes appended.
        9 => {
            for _ in 0..1 + rng.below(64) {
                b.push(rng.bits() as u8);
            }
        }
        // A chunk zeroed or filled with ones.
        10 | 11 if len > 0 => {
            let i = rng.below(len);
            let n = 1 + rng.below((len - i).min(128));
            let v = if rng.chance(1, 2) { 0 } else { 0xff };
            b[i..i + n].fill(v);
        }
        // A random word anywhere (unaligned).
        12 if len >= 8 => {
            let i = rng.below(len - 7);
            put64(b, i, rng.bits());
        }
        _ => b.push(rng.bits() as u8),
    }
}

/// The lengths to cut a seed of `len` bytes at: every one up to 256, then 64 more spread over the
/// rest, and the last 16.
pub fn cuts(len: usize) -> Vec<usize> {
    let mut v: Vec<usize> = (0..len.min(257)).collect();
    if len > 256 {
        let step = ((len - 256) / 64).max(1);
        v.extend((256..len).step_by(step));
        v.extend(len.saturating_sub(16)..len);
    }
    v.sort_unstable();
    v.dedup();
    v
}
