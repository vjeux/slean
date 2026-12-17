//! `Std.Internal.Parsec.ByteArray` (src/Std/Internal/Parsec/ByteArray.lean).

use lean_obj::{LByteArray, Nat, Value as _};
use lean_types::init::data::byte_array::basic::{Iterator, IteratorApi as _};

/// `skipWs it` (private): the iterator past the tabs, line feeds, carriage returns and spaces at
/// `it`; `it` itself when there are none.
#[lean_obj::lean_export(
    "_private.Std.Internal.Parsec.ByteArray.0.Std.Internal.Parsec.ByteArray.skipWs"
)]
pub fn skip_ws(it: Iterator) -> Iterator {
    let start = it.idx().to_u64().map_or(usize::MAX, |i| i as usize);
    let array = LByteArray::cast_ref(it.array().as_obj());
    let bytes = array.as_slice();
    let mut i = start;
    while i < bytes.len() && matches!(bytes[i], b'\t' | b'\n' | b'\r' | b' ') {
        i += 1;
    }
    if i == start {
        it
    } else {
        Iterator::mk(it.array().clone(), Nat::from_u64(i as u64))
    }
}

// `instance : Input ByteArray.Iterator UInt8 Nat` (ByteArray.lean): its fields, in order (the
// compiler's `_lam_0` .. `_lam_5`), over ByteArray.Iterator (Init/Data/ByteArray/Basic.lean).

/// The iterator's array and position.
fn parts(it: &lean_obj::Obj) -> (&LByteArray, Option<usize>) {
    let it = Iterator::cast_ref(it);
    (
        LByteArray::cast_ref(it.array().as_obj()),
        it.idx().to_u64().map(|i| i as usize),
    )
}

/// `pos it := it.pos` (`Iterator.idx`).
#[lean_obj::lean_export(
    "Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat._lam_0",
    boxed
)]
pub fn inst_input_iterator_uint8_nat_lam_0(it: &lean_obj::Obj) -> lean_obj::Obj {
    Iterator::cast_ref(it).idx().clone().into_obj()
}

/// `next it := it.next`: one byte on, unconditionally.
#[lean_obj::lean_export("Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat._lam_1")]
pub fn inst_input_iterator_uint8_nat_lam_1(it: lean_obj::Obj) -> lean_obj::Obj {
    let it = Iterator::from_obj(it);
    let idx = it.idx().add(&Nat::small(1));
    Iterator::mk(it.array().clone(), idx).into_obj()
}

/// `curr it := it.curr`: the byte at the position, `default` (0) past the end.
#[lean_obj::lean_export(
    "Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat._lam_2",
    boxed
)]
pub fn inst_input_iterator_uint8_nat_lam_2(it: &lean_obj::Obj) -> u8 {
    let (array, i) = parts(it);
    i.and_then(|i| array.as_slice().get(i).copied())
        .unwrap_or(0)
}

/// `hasNext it := it.hasNext`: the position is before the end.
#[lean_obj::lean_export(
    "Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat._lam_3",
    boxed
)]
pub fn inst_input_iterator_uint8_nat_lam_3(it: &lean_obj::Obj) -> u8 {
    let (array, i) = parts(it);
    u8::from(i.is_some_and(|i| i < array.as_slice().len()))
}

/// `next' it h := it.next' h`: one byte on.
#[lean_obj::lean_export("Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat._lam_4", erased = [1])]
pub fn inst_input_iterator_uint8_nat_lam_4(it: lean_obj::Obj) -> lean_obj::Obj {
    inst_input_iterator_uint8_nat_lam_1(it)
}

/// `curr' it h := it.curr' h`: the byte at the position (in bounds by `h`).
#[lean_obj::lean_export("Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat._lam_5", erased = [1], boxed)]
pub fn inst_input_iterator_uint8_nat_lam_5(it: &lean_obj::Obj) -> u8 {
    inst_input_iterator_uint8_nat_lam_2(it)
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__0___boxed" / 1;
        pap fn p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_1_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__1" / 1;
        pap fn p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__2___boxed" / 1;
        pap fn p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__3___boxed" / 1;
        pap fn p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_4_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__4" / 2;
        pap fn p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_ByteArray_instInputIteratorUInt8Nat___lam__5___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat", module = "Std.Internal.Parsec.ByteArray")] pub c_l_std_internal_parsec_bytearray_instinputiteratoruint8nat "Std.Internal.Parsec.ByteArray.instInputIteratorUInt8Nat" = {
        let v5573_x_1 = obj(p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_5_boxed_0());
        let v5573_x_2 = obj(p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_4_0());
        let v5573_x_3 = obj(p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_3_boxed_0());
        let v5573_x_4 = obj(p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_2_boxed_0());
        let v5573_x_5 = obj(p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_1_0());
        let v5573_x_6 = obj(p_l_std_internal_parsec_bytearray_instinputiteratoruint8nat_lam_0_boxed_0());
        ctor(0, [v5573_x_6.clone(), v5573_x_5.clone(), v5573_x_4.clone(), v5573_x_3.clone(), v5573_x_2.clone(), v5573_x_1.clone()], 0).finish()
    } }
}
