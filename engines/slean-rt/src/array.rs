//! Arrays and scalar arrays: the out-of-line entries of Lean's runtime that read or build elements
//! (conversions to and from lists, `mkArray`, `ByteArray`/`FloatArray` conversions, comparisons
//! and hashing). Ported from `src/runtime/object.cpp` of Lean v4.36.0 (Copyright Microsoft
//! Corporation, Apache 2.0), as slean-rt had them (engines/slean-rt/src/object.rs). Capacity
//! management (`lean_copy_expand_array`, `lean_sarray_ensure_capacity`) is layout work and stays
//! in slean-rt.

use lean_obj::{LArray, LByteArray, LFloatArray, Nat, Obj};
use lean_types::prelude::*;
use lean_types::{Boxed, List};

/// `List.toArray l` (`lean_array_mk`): one array of the list's length, filled in order, as Lean's
/// runtime builds it.
pub fn array_mk(l: List<Obj>) -> LArray<Obj> {
    let room = LArray::with_capacity(l.len());
    l.iter().fold(room, |a, x| a.push(x.clone()))
}

/// `Array.toList a` (`lean_array_to_list`): consed from the last element, as Lean's runtime does.
pub fn array_to_list(a: LArray<Obj>) -> List<Obj> {
    let elems = a.as_slice().iter().rev();
    elems.fold(List::nil(), |l, x| List::cons(x.clone(), l))
}

/// `Array.replicate n v` (`lean_mk_array`): a size that does not fit a machine word is out of
/// memory, as in Lean.
pub fn mk_array(n: &Nat, v: Obj) -> LArray<Obj> {
    let size = match (n.to_small(), n.limbs()) {
        (Some(s), _) => s,
        (None, Some([])) => 0,
        (None, Some([s])) => *s as usize,
        _ => slean_rt_core::object::lean_internal_panic_out_of_memory(),
    };
    LArray::replicate(size, v)
}

/// `Array.emptyWithCapacity n` (`lean_mk_empty_array_with_capacity`): room for more than the small numbers count is out of
/// memory, as in Lean.
pub fn empty_with_capacity<T: lean_obj::Value>(n: &Nat) -> LArray<T> {
    match n.to_small() {
        Some(n) => LArray::with_capacity(n),
        None => slean_rt_core::object::lean_internal_panic_out_of_memory(),
    }
}

/// [`mk_array`] with the size owned, as `lean_mk_array` takes it.
pub fn mk_array_owned(n: Nat, v: Obj) -> LArray<Obj> {
    mk_array(&n, v)
}

/// `ByteArray.mk a` (`lean_byte_array_mk`): the elements are boxed `UInt8`s.
pub fn byte_array_mk(a: LArray<Obj>) -> LByteArray {
    let bytes: Vec<u8> = a
        .iter()
        .map(|x| x.unbox().expect("a boxed UInt8") as u8)
        .collect();
    LByteArray::from_slice(&bytes)
}

/// `ByteArray.data a` (`lean_byte_array_data`).
pub fn byte_array_data(a: LByteArray) -> LArray<Obj> {
    filled(a.len(), Obj::boxed(0), |i| {
        Obj::boxed(a.as_slice()[i] as usize)
    })
}

/// `FloatArray.mk a` (`lean_float_array_mk`): the elements are boxed `Float`s.
pub fn float_array_mk(a: LArray<Boxed<f64>>) -> LFloatArray {
    let xs: Vec<f64> = a.iter().map(|x| x.get()).collect();
    LFloatArray::from_slice(&xs)
}

/// `FloatArray.data a` (`lean_float_array_data`).
pub fn float_array_data(a: LFloatArray) -> LArray<Boxed<f64>> {
    filled(a.len(), Boxed::new(0.0), |i| Boxed::new(a.as_slice()[i]))
}

/// An array of `n` elements `f(0), …, f(n - 1)`, allocated once at its size (`fill` holds the
/// slots meanwhile), as Lean's runtime builds arrays.
fn filled<T: lean_obj::Value + Clone>(n: usize, fill: T, f: impl Fn(usize) -> T) -> LArray<T> {
    let mut a = LArray::replicate(n, fill);
    {
        let mut m = a.make_mut();
        for i in 0..n {
            m.set(i, f(i));
        }
    }
    a
}

/// `ByteArray.hash a` (`lean_byte_array_hash`).
pub fn byte_array_hash(a: &LByteArray) -> u64 {
    slean_rt_core::hash::hash_str(a.as_slice(), 11)
}

/// `a < b` on byte arrays (`lean_byte_array_lt`): lexicographic.
pub fn byte_array_lt(a: &LByteArray, b: &LByteArray) -> bool {
    a.as_slice() < b.as_slice()
}

/// `compare a b` on byte arrays (`lean_byte_array_compare`): `Ordering`'s constructor index.
pub fn byte_array_compare(a: &LByteArray, b: &LByteArray) -> u8 {
    (a.as_slice().cmp(b.as_slice()) as i8 as u8).wrapping_add(1)
}

/// Equality of two byte arrays of the same size (`lean_sarray_eq_cold` on `ByteArray`).
pub fn byte_array_eq(a: &LByteArray, b: &LByteArray) -> bool {
    a.as_slice() == b.as_slice()
}
