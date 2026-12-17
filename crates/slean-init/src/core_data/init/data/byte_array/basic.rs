//! Init/Data/ByteArray/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::{LByteArray, Value};
use lean_types::{Boxed, BoxedApi, ByteArray, List, ListApi};

/// `ByteArray.toList bs`: its bytes, in order.
#[lean_obj::lean_export("ByteArray.toList", boxed)]
pub fn byte_array_to_list(bs: &ByteArray) -> List<Boxed<u8>> {
    let b = LByteArray::cast_ref(bs.as_obj()).as_slice();
    List::from_vec(b.iter().map(|&b| Boxed::new(b)).collect())
}

/// `ByteArray.isEmpty bs`: `bs.size == 0`.
#[lean_obj::lean_export("ByteArray.isEmpty", boxed)]
pub fn byte_array_is_empty(bs: &ByteArray) -> bool {
    LByteArray::cast_ref(bs.as_obj()).as_slice().is_empty()
}

/// `ByteArray.fastAppend a b`: `b.copySlice 0 a a.size b.size false`, `a`'s bytes then `b`'s.
#[lean_obj::lean_export("ByteArray.fastAppend", boxed)]
pub fn byte_array_fast_append(a: ByteArray, b: &ByteArray) -> ByteArray {
    let mut v = LByteArray::cast_ref(a.as_obj()).as_slice().to_vec();
    v.extend_from_slice(LByteArray::cast_ref(b.as_obj()).as_slice());
    ByteArray::from_obj(LByteArray::from_slice(&v).into_obj())
}

/// `ByteArray.instGetElemNatUInt8LtSize`'s `getElem xs i _` (`_lam_0`): `xs[i]`.
#[lean_obj::lean_export("ByteArray.instGetElemNatUInt8LtSize._lam_0", erased = [2], boxed)]
pub fn byte_array_get_elem_nat_lam(xs: &lean_obj::Obj, i: &lean_obj::Obj) -> u8 {
    let i = lean_obj::Nat::cast_ref(i)
        .to_small()
        .expect("an index below the size");
    LByteArray::cast_ref(xs).as_slice()[i]
}

/// `ByteArray.instGetElemUSizeUInt8LtNatValToFinSize`'s `getElem xs i _` (`_lam_0`): `xs[i]`.
#[lean_obj::lean_export("ByteArray.instGetElemUSizeUInt8LtNatValToFinSize._lam_0", erased = [2], boxed)]
pub fn byte_array_get_elem_usize_lam(xs: &lean_obj::Obj, i: usize) -> u8 {
    LByteArray::cast_ref(xs).as_slice()[i]
}

/// `ByteArray.instSizeOfIterator`'s `sizeOf i` (`_lam_0`): `i.array.size - i.idx`.
#[lean_obj::lean_export("ByteArray.instSizeOfIterator._lam_0", boxed)]
pub fn byte_array_size_of_iterator_lam(it: &lean_obj::Obj) -> lean_obj::Obj {
    let c = it.ctor().expect("a ByteArray.Iterator");
    let size = LByteArray::cast_ref(c.field(0)).as_slice().len();
    let idx = lean_obj::Nat::cast_ref(c.field(1));
    lean_obj::Nat::small(size).sub(idx).into_obj()
}
