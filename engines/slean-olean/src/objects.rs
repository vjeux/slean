//! The bytes of the objects of a compacted region: one definition for whoever writes one, the compactor
//! ([`crate::writer`]) and slean-pack's image of a library. [`crate::layout`] reads their sizes and pointers
//! back.
//!
//! Lean's layouts (`lean.h`), with the headers `object_compactor` gives them (lean4 `src/runtime/compact.cpp`,
//! `lean_set_non_heap_header`, v4.36.0): a reference count of 0, and as size the object's own for a
//! constructor, a bignum, a closure, a thunk, a task, a promise and a reference, 1 for the others.

use crate::error::{Result, corrupt};
use crate::image::{
    TAG_ARRAY, TAG_CLOSURE, TAG_MAX_CTOR, TAG_MPZ, TAG_PROMISE, TAG_REF, TAG_SCALAR_ARRAY,
    TAG_STRING, TAG_TASK, TAG_THUNK,
};

/// An object to write. What it holds is given as words: an object's address, or a boxed scalar.
#[derive(Clone, Copy, Debug)]
pub enum Object<'a> {
    /// A constructor: its tag, its fields, and its scalars' bytes, zeros after them up to a multiple of
    /// 8 not needed.
    Ctor {
        tag: u8,
        fields: &'a [u64],
        scalars: &'a [u8],
    },
    Array(&'a [u64]),
    /// The elements' size and their bytes.
    ScalarArray(u8, &'a [u8]),
    /// UTF-8 bytes (without the NUL at their end) and the number of characters.
    String(&'a [u8], u64),
    /// The sign and the 64-bit digits, the lowest first (GMP's layout).
    Mpz(bool, &'a [u64]),
    Thunk(u64),
    Task(u64),
    Promise(u64),
    Ref(u64),
    /// Its code's address, its arity and the arguments it has.
    Closure {
        fun: u64,
        arity: u16,
        fixed: &'a [u64],
    },
}

impl Object<'_> {
    /// Its size in bytes, before alignment to 8; an error for one Lean has no room for.
    #[inline]
    pub fn size(&self) -> Result<usize> {
        Ok(match self {
            Object::Ctor {
                tag,
                fields,
                scalars,
            } => {
                if *tag > TAG_MAX_CTOR || fields.len() > 255 {
                    return Err(corrupt(format!("constructor tag {tag}")));
                }
                let size = 8 + 8 * fields.len() + scalars.len().next_multiple_of(8);
                if size >= 1 << 16 {
                    return Err(corrupt(format!("constructor size {size}")));
                }
                size
            }
            Object::Array(elems) => 24 + 8 * elems.len(),
            Object::ScalarArray(_, data) => 24 + data.len(),
            Object::String(bytes, _) => 32 + bytes.len() + 1,
            Object::Mpz(_, limbs) => 24 + 8 * limbs.len(),
            Object::Thunk(_) | Object::Task(_) => 24,
            Object::Promise(_) | Object::Ref(_) => 16,
            Object::Closure { fixed, .. } => {
                let size = 24 + 8 * fixed.len();
                if size >= 1 << 16 {
                    return Err(corrupt(format!("closure size {size}")));
                }
                size
            }
        })
    }

    /// Its bytes into `out`: of its `size` ([`Object::size`]) at least, all zeros until now, and to be
    /// read at `address`.
    #[inline]
    pub fn write(&self, size: usize, address: u64, out: &mut [u8]) {
        let header = |out: &mut [u8], cs_sz: u16, other: u8, tag: u8| {
            out[4..6].copy_from_slice(&cs_sz.to_le_bytes());
            out[6] = other;
            out[7] = tag;
        };
        let put = |out: &mut [u8], at: usize, w: u64| {
            out[at..at + 8].copy_from_slice(&w.to_le_bytes());
        };
        let words = |out: &mut [u8], at: usize, ws: &[u64]| {
            for (b, w) in out[at..].chunks_exact_mut(8).zip(ws) {
                b.copy_from_slice(&w.to_le_bytes());
            }
        };
        // (`lean_set_non_heap_header` keeps the low 16 bits of a bignum's size: spec 017 FR22)
        let own = size as u16;
        match *self {
            Object::Ctor {
                tag,
                fields,
                scalars,
            } => {
                header(out, own, fields.len() as u8, tag);
                words(out, 8, fields);
                let at = 8 + 8 * fields.len();
                out[at..at + scalars.len()].copy_from_slice(scalars);
            }
            Object::Array(elems) => {
                header(out, 1, 0, TAG_ARRAY);
                words(out, 8, &[elems.len() as u64; 2]);
                words(out, 24, elems);
            }
            Object::ScalarArray(elem, data) => {
                let n = data.len() / usize::from(elem.max(1));
                header(out, 1, elem, TAG_SCALAR_ARRAY);
                words(out, 8, &[n as u64; 2]);
                out[24..24 + data.len()].copy_from_slice(data);
            }
            Object::String(bytes, chars) => {
                let sz = bytes.len() as u64 + 1;
                header(out, 1, 0, TAG_STRING);
                words(out, 8, &[sz, sz, chars]);
                out[32..32 + bytes.len()].copy_from_slice(bytes);
            }
            Object::Mpz(neg, limbs) => {
                // GMP: { int _mp_alloc; int _mp_size; mp_limb_t * _mp_d } then the limbs.
                header(out, own, 0, TAG_MPZ);
                let n = limbs.len() as i32;
                out[8..12].copy_from_slice(&n.to_le_bytes());
                let signed = if neg { -n } else { n };
                out[12..16].copy_from_slice(&signed.to_le_bytes());
                put(out, 16, address + 24);
                words(out, 24, limbs);
            }
            Object::Thunk(w) => {
                header(out, own, 0, TAG_THUNK);
                put(out, 8, w);
            }
            Object::Task(w) => {
                header(out, own, 0, TAG_TASK);
                put(out, 8, w);
            }
            Object::Promise(w) => {
                header(out, own, 0, TAG_PROMISE);
                put(out, 8, w);
            }
            Object::Ref(w) => {
                header(out, own, 0, TAG_REF);
                put(out, 8, w);
            }
            Object::Closure { fun, arity, fixed } => {
                header(out, own, 0, TAG_CLOSURE);
                put(out, 8, fun);
                out[16..18].copy_from_slice(&arity.to_le_bytes());
                out[18..20].copy_from_slice(&(fixed.len() as u16).to_le_bytes());
                words(out, 24, fixed);
            }
        }
    }
}
