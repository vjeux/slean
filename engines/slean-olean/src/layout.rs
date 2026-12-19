//! Lean's object layouts (`lean.h`, lean4 `src/runtime/compact.cpp`, v4.36.0): an object's size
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

/// The layout of the object whose bytes start `b`, from its header and the fields its size
/// depends on, or why it can have none (its header, or those fields, cut short; a size its
/// fields cannot have; a tag no compacted region holds). `gmp`: its bignums are GMP's
/// (`__mpz_struct`), else Lean's own. A bignum's size is taken from its digit count: Lean's
/// compactor writes an object's size into the 16-bit header field unchecked
/// (`lean_set_non_heap_header`), so a bignum of 64 KiB or more (8,189 GMP limbs: `2 ^ 2 ^ 19`)
/// holds it there modulo 2^16. Nothing past those fields is read: whether the object fits in
/// what holds it is the caller's to check.
#[inline]
pub fn layout(b: &[u8], gmp: bool) -> Result<Layout, String> {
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
            if !matches!(esz, 1 | 2 | 4 | 8) || n > cap {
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
        TAG_MPZ if gmp => {
            let size = b.get(12..16).ok_or("a truncated bignum")?;
            let limbs = i32::from_le_bytes(size.try_into().unwrap()).unsigned_abs();
            data(24 + 8 * limbs as usize)
        }
        TAG_MPZ => {
            let digits = word(16).ok_or("a truncated bignum")?;
            data(sized(digits, 4, 32, "a bignum")?)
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
