//! Lean's object layouts (`lean.h`, lean4 `src/runtime/compact.cpp`, v4.37.0): an object's size
//! and where its pointer words are, read from its own bytes. One definition for every reader of
//! compacted regions: the image reader ([`crate::image`]) and slean-olean-abi's validator of the
//! regions Lean's frontend maps (spec 017 FR22).

use crate::image::{
    TAG_ARRAY, TAG_CLOSURE, TAG_MAX_CTOR, TAG_MPZ, TAG_PROMISE, TAG_REF, TAG_SCALAR_ARRAY,
    TAG_STRING, TAG_TASK, TAG_THUNK,
};

/// An object's extent and pointer words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Its size in bytes, before alignment to 8.
    pub size: usize,
    /// Its pointer words: `count` of them, from byte `first` on.
    pub first: usize,
    pub count: usize,
    /// Whether those words may be null (a thunk's, a task's, a reference's or a promise's).
    pub null_ok: bool,
}

/// Whether an element of a scalar array can have so many bytes: a `ByteArray`'s has 1, a `Float32Array`'s 4, a `FloatArray`'s 8.
#[inline]
pub fn is_an_element(bytes: u8) -> bool {
    matches!(bytes, 1 | 2 | 4 | 8)
}

/// The layout of the object whose bytes start `b`, from its header and the fields its size
/// depends on, or why it can have none (its header, or those fields, cut short; a size its
/// fields cannot have; a tag no compacted region holds). Its bignums are GMP's
/// (`__mpz_struct`: [`crate::header::FLAG_GMP`]). A bignum's size is taken from its digit count: Lean's
/// compactor writes an object's size into the 16-bit header field unchecked
/// (`lean_set_non_heap_header`), so a bignum of 64 KiB or more (8,189 GMP limbs: `2 ^ 2 ^ 19`)
/// holds it there modulo 2^16. Nothing past those fields is read: whether the object fits in
/// what holds it is the caller's to check.
#[inline]
pub fn layout(b: &[u8]) -> Result<Layout, String> {
    let h = b.get(..8).ok_or("a truncated object header")?;
    let cs_sz = u16::from_le_bytes([h[4], h[5]]) as usize;
    let (other, tag) = (h[6], h[7]);
    let word = |o: usize| {
        b.get(o..o + 8)
            .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
    };
    let data = |size: usize| Layout {
        size,
        first: 0,
        count: 0,
        null_ok: false,
    };
    let held = |size: usize, first: usize, count: usize, null_ok: bool| Layout {
        size,
        first,
        count,
        null_ok,
    };
    let sized = |n: u64, elem: u64, header: u64, what: &str| {
        n.checked_mul(elem)
            .and_then(|b| b.checked_add(header))
            .and_then(|s| usize::try_from(s).ok())
            .ok_or_else(|| format!("{what} too large"))
    };
    Ok(match tag {
        0..=TAG_MAX_CTOR => {
            let n = other as usize;
            if cs_sz < 8 + 8 * n {
                return Err(format!("a constructor of size {cs_sz} with {n} fields"));
            }
            held(cs_sz, 8, n, false)
        }
        TAG_ARRAY => {
            let (Some(n), Some(cap)) = (word(8), word(16)) else {
                return Err("a truncated array".into());
            };
            if n > cap {
                return Err(format!("an array of size {n} over its capacity {cap}"));
            }
            held(sized(cap, 8, 24, "an array")?, 24, n as usize, false)
        }
        TAG_SCALAR_ARRAY => {
            let (Some(n), Some(cap)) = (word(8), word(16)) else {
                return Err("a truncated scalar array".into());
            };
            let esz = u64::from(other);
            if !is_an_element(other) || n > cap {
                return Err(format!(
                    "a scalar array of size {n}, capacity {cap}, element size {esz}"
                ));
            }
            data(sized(cap, esz, 24, "a scalar array")?)
        }
        TAG_STRING => {
            let (Some(n), Some(cap)) = (word(8), word(16)) else {
                return Err("a truncated string".into());
            };
            if n == 0 || n > cap {
                return Err(format!("a string of size {n}, capacity {cap}"));
            }
            data(sized(cap, 1, 32, "a string")?)
        }
        TAG_MPZ => {
            let size = b.get(12..16).ok_or("a truncated bignum")?;
            let limbs = i32::from_le_bytes(size.try_into().unwrap()).unsigned_abs();
            data(24 + 8 * limbs as usize)
        }
        TAG_CLOSURE => {
            let fixed = b.get(18..20).ok_or("a truncated closure")?;
            let fixed = u16::from_le_bytes([fixed[0], fixed[1]]) as usize;
            held(24 + 8 * fixed, 24, fixed, false)
        }
        TAG_THUNK => held(24, 8, 2, true),
        TAG_TASK => held(24, 8, 1, true),
        TAG_REF | TAG_PROMISE => held(16, 8, 1, true),
        t => return Err(format!("an object with tag {t} in a compacted region")),
    })
}
/// The objects that a region of terms has, in words, as Lean's compactor writes them: the count 0, so that nobody counts or
/// frees them.
pub mod words {
    use crate::image::{TAG_ARRAY, TAG_MPZ, TAG_STRING};

    /// The largest number that is a scalar.
    pub const MOST_BOXED: u64 = u64::MAX >> 1;

    /// The scalar `n`, at most [`MOST_BOXED`].
    #[inline]
    pub const fn boxed(n: u64) -> u64 {
        n << 1 | 1
    }

    const fn head(size: usize, other: usize, tag: u8) -> u64 {
        // fits: `size` below 2^16 and `other` below 2^8, as the callers have them
        (size as u64) << 32 | (other as u64) << 48 | (tag as u64) << 56
    }

    /// The first word of a constructor `tag` with `fields` objects and `scalars` bytes after them.
    #[inline]
    pub const fn ctor_head(tag: u8, fields: usize, scalars: usize) -> u64 {
        assert!(fields < 256 && scalars <= 4096);
        head(8 + 8 * fields + scalars, fields, tag)
    }

    /// An array's words before its `n` elements.
    pub const fn array_head(n: usize) -> [u64; 3] {
        [head(1, 0, TAG_ARRAY), n as u64, n as u64]
    }

    /// A number's words before its `n` digits, the lowest first, which lie at the address `digits`: the object's own words from the fourth on.
    pub const fn digits_head(digits: u64, n: usize, is_below_zero: bool) -> [u64; 3] {
        // (the lowest 16 bits of its size, as the compactor has them)
        let size = (24 + 8 * n) & 0xFFFF;
        let signed = if is_below_zero {
            (n as u32).wrapping_neg()
        } else {
            n as u32
        };
        [
            head(size, 0, TAG_MPZ),
            n as u32 as u64 | (signed as u64) << 32,
            digits,
        ]
    }

    /// A string's words before its text, which a NUL follows.
    pub fn string_head(text: &str) -> [u64; 4] {
        let size = text.len() as u64 + 1;
        [
            head(1, 0, TAG_STRING),
            size,
            size,
            text.chars().count() as u64,
        ]
    }

    /// The number `n`, no scalar, whose digit lies at the address `digit`: the object's own last word.
    pub const fn one_digit(digit: u64, n: u64) -> [u64; 4] {
        // (one digit has room, and one is there)
        [head(32, 0, TAG_MPZ), 1 | 1 << 32, digit, n]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR83: what `words` writes is what `layout` reads.
    #[test]
    fn words_are_what_they_say() {
        let bytes = |w: &[u64]| w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let sizes = |w: &[u64]| layout(&bytes(w)).map(|l| (l.size, l.first, l.count));
        assert_eq!(sizes(&[words::ctor_head(5, 2, 8), 0, 0, 0]), Ok((32, 8, 2)));
        assert_eq!(sizes(&[words::ctor_head(0, 0, 0)]), Ok((8, 8, 0)));
        assert_eq!(sizes(&words::string_head("aé")), Ok((36, 0, 0)));
        assert_eq!(words::string_head("aé")[3], 2, "characters");
        assert_eq!(sizes(&words::one_digit(0x1018, 1 << 63)), Ok((32, 0, 0)));
        assert_eq!(words::boxed(words::MOST_BOXED), u64::MAX);
    }
}
