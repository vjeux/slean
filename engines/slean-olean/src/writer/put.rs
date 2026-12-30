//! An object as it's written.

use super::Node;
use crate::error::{Error, Result, corrupt};
use crate::image::{
    TAG_ARRAY, TAG_CLOSURE, TAG_MAX_CTOR, TAG_MPZ, TAG_PROMISE, TAG_REF, TAG_SCALAR_ARRAY,
    TAG_STRING, TAG_TASK, TAG_THUNK,
};
use slean_base::hash::table::FxHasher;
use std::hash::Hasher as _;
use std::ops::Range;

/// Puts an object behind `buf`, whose first byte lies at `base`, `words` being those of what it holds: where it begins. It ends where `buf` does.
pub(super) fn put<Id>(
    buf: &mut Vec<u8>,
    node: &Node<'_, Id>,
    words: &[u64],
    base: u64,
    closures: bool,
) -> Result<usize> {
    let at = buf.len();
    // (count 0; the size, or 1; what the kind has besides; the kind)
    let header = |size: usize, other: u8, tag: u8| {
        u64::from(size as u16) << 32 | u64::from(other) << 48 | u64::from(tag) << 56
    };
    match *node {
        Node::Ctor {
            tag,
            ref fields,
            scalars,
        } => {
            if tag > TAG_MAX_CTOR || fields.len() > 255 {
                return Err(corrupt(format!("constructor tag {tag}")));
            }
            let first = 8 + 8 * fields.len();
            let size = first + scalars.len();
            // (kept as it is, of no whole words too, as `copy_object` does)
            if size >= 1 << 16 {
                return Err(corrupt(format!("constructor size {size}")));
            }
            let o = room(buf, size);
            set(o, 0, &[header(size, fields.len() as u8, tag)]);
            set(o, 8, words);
            o[first..size].copy_from_slice(scalars);
        }
        Node::Array(ref elems) => {
            let n = elems.len() as u64;
            let o = room(buf, 24 + 8 * elems.len());
            set(o, 0, &[header(1, 0, TAG_ARRAY), n, n]);
            set(o, 24, words);
        }
        Node::ScalarArray(elem, data) => {
            let n = (data.len() / (elem.max(1) as usize)) as u64;
            let o = room(buf, 24 + data.len());
            set(o, 0, &[header(1, elem, TAG_SCALAR_ARRAY), n, n]);
            o[24..24 + data.len()].copy_from_slice(data);
        }
        Node::String(bytes, chars) => {
            let n = bytes.len() + 1;
            let o = room(buf, 32 + n);
            set(o, 0, &[header(1, 0, TAG_STRING), n as u64, n as u64, chars]);
            o[32..32 + bytes.len()].copy_from_slice(bytes);
        }
        Node::Mpz(neg, ref limbs) => {
            // GMP: { int _mp_alloc; int _mp_size; mp_limb_t * _mp_d } then the limbs.
            let size = 24 + 8 * limbs.len();
            let n = limbs.len() as i32;
            let signed = if neg { -n } else { n };
            let counts = u64::from(n as u32) | u64::from(signed as u32) << 32;
            let o = room(buf, size);
            set(
                o,
                0,
                &[header(size, 0, TAG_MPZ), counts, limbs_at(base, at)],
            );
            set(o, 24, limbs);
        }
        Node::Closure {
            fun,
            arity,
            ref fixed,
        } => {
            if !closures {
                return Err(Error::Unwritable(
                    "Closures cannot be compacted (unless explicitly calling \
                     `CompactedRegion.save (allowClosures := true)`). One possible cause of \
                     this error is trying to store a function in a persistent environment \
                     extension."
                        .into(),
                ));
            }
            let size = 24 + 8 * fixed.len();
            if size >= 1 << 16 {
                return Err(corrupt(format!("closure size {size}")));
            }
            let counts = u64::from(arity) | (fixed.len() as u64) << 16;
            let o = room(buf, size);
            set(o, 0, &[header(size, 0, TAG_CLOSURE), fun, counts]);
            set(o, 24, words);
        }
        Node::Thunk(_) | Node::Task(_) | Node::Promise(_) | Node::Ref(_) => {
            let (tag, size) = match node {
                Node::Thunk(_) => (TAG_THUNK, 24),
                Node::Task(_) => (TAG_TASK, 24),
                Node::Promise(_) => (TAG_PROMISE, 16),
                _ => (TAG_REF, 16),
            };
            let o = room(buf, size);
            set(o, 0, &[header(size, 0, tag)]);
            set(o, 8, words);
        }
    }
    Ok(at)
}

/// Room behind `buf` for an object of `size` bytes: zeros, up to a whole word.
fn room(buf: &mut Vec<u8>, size: usize) -> &mut [u8] {
    let at = buf.len();
    buf.resize(at + size.next_multiple_of(8), 0);
    &mut buf[at..]
}

/// Writes `words` into the object `o`, from its byte `at` on.
fn set(o: &mut [u8], at: usize, words: &[u64]) {
    for (to, w) in o[at..].as_chunks_mut::<8>().0.iter_mut().zip(words) {
        *to = w.to_le_bytes();
    }
}

/// Where a big number that begins at `at` says that its limbs are.
fn limbs_at(base: u64, at: usize) -> u64 {
    base + at as u64 + 24
}

/// Its words that say so: of all that's written, only these say where the object itself lies.
const OWN: Range<usize> = 16..24;

/// An object that was [`put`] with another `base`, or elsewhere, and lies at `at` from now on.
pub(super) fn lies_at(object: &mut [u8], base: u64, at: usize) {
    if object[7] == TAG_MPZ {
        object[OWN].copy_from_slice(&limbs_at(base, at).to_le_bytes());
    }
}

/// The bytes of an object that say what it holds.
pub(super) fn held(object: &[u8]) -> Range<usize> {
    let word = |at: usize| words(&object[at..at + 8]).next().expect("one word");
    match object[7] {
        0..=TAG_MAX_CTOR => 8..8 + 8 * object[6] as usize,
        TAG_ARRAY => 24..24 + 8 * word(8) as usize,
        TAG_CLOSURE => 24..24 + 8 * (word(16) >> 16) as u16 as usize,
        TAG_THUNK | TAG_TASK | TAG_REF | TAG_PROMISE => 8..16,
        _ => 8..8,
    }
}

pub(super) fn words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    (bytes.as_chunks::<8>().0.iter()).map(|w| u64::from_le_bytes(*w))
}

/// A hash of an object's bytes, but for where a big number lies.
pub(super) fn hash_of(object: &[u8]) -> u64 {
    let mut h = FxHasher::default();
    if object[7] == TAG_MPZ {
        h.write(&object[..OWN.start]);
        h.write(&object[OWN.end..]);
    } else {
        h.write(object);
    }
    h.finish()
}

/// [`hash_of`], with what `stands` for each word that says what the object holds.
pub(super) fn hash_as(object: &[u8], stands: impl Fn(u64) -> u64) -> u64 {
    let held = held(object);
    if held.is_empty() {
        return hash_of(object);
    }
    let mut h = FxHasher::default();
    h.write(&object[..held.start]);
    words(&object[held.clone()]).for_each(|w| h.write_u64(stands(w)));
    h.write(&object[held.end..]);
    h.finish()
}

/// Whether what begins `there` is `object`, but for where a big number lies. (Its first 16 bytes say how long an object is: a shorter one, behind
/// which something else follows, isn't taken for it.)
pub(super) fn is_same(there: &[u8], object: &[u8]) -> bool {
    let n = object.len();
    there.len() >= n
        && match object[7] {
            TAG_MPZ => {
                there[..OWN.start] == object[..OWN.start] && there[OWN.end..n] == object[OWN.end..]
            }
            _ => there[..n] == *object,
        }
}
