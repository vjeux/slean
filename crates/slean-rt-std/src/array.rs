//! Arrays and scalar arrays: the out-of-line entries of Lean's runtime that read or build elements
//! (conversions to and from lists, `mkArray`, `ByteArray`/`FloatArray` conversions, comparisons
//! and hashing). Ported from `src/runtime/object.cpp` of Lean v4.36.0 (Copyright Microsoft
//! Corporation, Apache 2.0), as slean-rt had them (crates/slean-rt/src/object.rs). Capacity
//! management (`lean_copy_expand_array`, `lean_sarray_ensure_capacity`) is layout work and stays
//! in slean-rt.

use lean_obj::{LArray, LByteArray, LFloatArray, Nat, Obj};
use lean_types::prelude::*;
use lean_types::{Boxed, List};

/// `List.toArray l` (`lean_array_mk`).
pub fn array_mk(l: List<Obj>) -> LArray<Obj> {
    LArray::from_vec(l.iter().cloned().collect())
}

/// `Array.toList a` (`lean_array_to_list`).
pub fn array_to_list(a: LArray<Obj>) -> List<Obj> {
    List::from_vec(a.iter().cloned().collect())
}

/// `Array.replicate n v` (`lean_mk_array`): a size that does not fit a machine word is out of
/// memory, as in Lean.
pub fn mk_array(n: &Nat, v: Obj) -> LArray<Obj> {
    let size = match (n.to_small(), n.limbs()) {
        (Some(s), _) => s,
        (None, Some([])) => 0,
        (None, Some([s])) => *s as usize,
        _ => slean_rt::object::internal_panic(b"out of memory"),
    };
    LArray::replicate(size, v)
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
    LArray::from_vec(
        a.as_slice()
            .iter()
            .map(|&b| Obj::boxed(b as usize))
            .collect(),
    )
}

/// `FloatArray.mk a` (`lean_float_array_mk`): the elements are boxed `Float`s.
pub fn float_array_mk(a: LArray<Boxed<f64>>) -> LFloatArray {
    let xs: Vec<f64> = a.iter().map(|x| x.get()).collect();
    LFloatArray::from_slice(&xs)
}

/// `FloatArray.data a` (`lean_float_array_data`).
pub fn float_array_data(a: LFloatArray) -> LArray<Boxed<f64>> {
    LArray::from_vec(a.as_slice().iter().map(|&x| Boxed::new(x)).collect())
}

/// `ByteArray.hash a` (`lean_byte_array_hash`).
pub fn byte_array_hash(a: &LByteArray) -> u64 {
    slean_rt::hash::hash_str(a.as_slice(), 11)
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
