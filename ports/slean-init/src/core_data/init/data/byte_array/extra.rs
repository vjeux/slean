//! Init/Data/ByteArray/Extra.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::{LByteArray, LString, Value};
use lean_types::ByteArray;
use lean_types::prelude::*;

/// `ByteArray.toUInt64LE!`: eight bytes read little-endian; otherwise the `assert!` panic and 0.
#[lean_obj::lean_export("ByteArray.toUInt64LE!", boxed)]
pub fn byte_array_to_uint64_le_bang(bs: &ByteArray) -> u64 {
    let b = LByteArray::cast_ref(bs.as_obj()).as_slice();
    if b.len() != 8 {
        let d = lean_types::Boxed::new(0u64);
        let r = lean_obj::lean_h::panic_fn_borrowed(
            d.as_obj(),
            LString::new(
                "PANIC at ByteArray.toUInt64LE! Init.Data.ByteArray.Extra:21:2: assertion \
                 violation: bs.size == 8\n  ",
            ),
        );
        return lean_types::Boxed::<u64>::from_obj(r).get();
    }
    u64::from_le_bytes(b.try_into().expect("eight bytes"))
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.ugetUInt16LE._auto_1", module = "Init.Data.ByteArray.Extra")] pub c_l_bytearray_ugetuint16le_auto_1 "ByteArray.ugetUInt16LE._auto_1" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_21();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.ugetUInt32LE._auto_1", module = "Init.Data.ByteArray.Extra")] pub c_l_bytearray_ugetuint32le_auto_1 "ByteArray.ugetUInt32LE._auto_1" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_21();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_0 "ByteArray.ugetUInt32LE._auto_1._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_1 "ByteArray.ugetUInt32LE._auto_1._closed_1" = {
        let x_1 = s("Parser");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_10 "ByteArray.ugetUInt32LE._auto_1._closed_10" = {
        let x_1 = s("tacticGet_elem_tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_11 "ByteArray.ugetUInt32LE._auto_1._closed_11" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_10();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_12 "ByteArray.ugetUInt32LE._auto_1._closed_12" = {
        let x_1 = s("get_elem_tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_13 "ByteArray.ugetUInt32LE._auto_1._closed_13" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_12();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_14 "ByteArray.ugetUInt32LE._auto_1._closed_14" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_13();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_15 "ByteArray.ugetUInt32LE._auto_1._closed_15" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_14();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_11();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_16 "ByteArray.ugetUInt32LE._auto_1._closed_16" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_15();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_17 "ByteArray.ugetUInt32LE._auto_1._closed_17" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_16();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_18 "ByteArray.ugetUInt32LE._auto_1._closed_18" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_17();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_19 "ByteArray.ugetUInt32LE._auto_1._closed_19" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_18();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_7();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_2 "ByteArray.ugetUInt32LE._auto_1._closed_2" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_20 "ByteArray.ugetUInt32LE._auto_1._closed_20" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_19();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_21 "ByteArray.ugetUInt32LE._auto_1._closed_21" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_20();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_4();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_3 "ByteArray.ugetUInt32LE._auto_1._closed_3" = {
        let x_1 = s("tacticSeq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_4 "ByteArray.ugetUInt32LE._auto_1._closed_4" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_3();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_2();
        let x_3 = c_l_bytearray_ugetuint32le_auto_1_closed_1();
        let x_4 = c_l_bytearray_ugetuint32le_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_5 "ByteArray.ugetUInt32LE._auto_1._closed_5" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_6 "ByteArray.ugetUInt32LE._auto_1._closed_6" = {
        let x_1 = s("tacticSeq1Indented");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_7 "ByteArray.ugetUInt32LE._auto_1._closed_7" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_6();
        let x_2 = c_l_bytearray_ugetuint32le_auto_1_closed_2();
        let x_3 = c_l_bytearray_ugetuint32le_auto_1_closed_1();
        let x_4 = c_l_bytearray_ugetuint32le_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_8 "ByteArray.ugetUInt32LE._auto_1._closed_8" = {
        let x_1 = s("null");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_ugetuint32le_auto_1_closed_9 "ByteArray.ugetUInt32LE._auto_1._closed_9" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.ugetUInt64LE._auto_1", module = "Init.Data.ByteArray.Extra")] pub c_l_bytearray_ugetuint64le_auto_1 "ByteArray.ugetUInt64LE._auto_1" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_21();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.usetUInt16LE._auto_1", module = "Init.Data.ByteArray.Extra")] pub c_l_bytearray_usetuint16le_auto_1 "ByteArray.usetUInt16LE._auto_1" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_21();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.usetUInt32LE._auto_1", module = "Init.Data.ByteArray.Extra")] pub c_l_bytearray_usetuint32le_auto_1 "ByteArray.usetUInt32LE._auto_1" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_21();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.usetUInt64LE._auto_1", module = "Init.Data.ByteArray.Extra")] pub c_l_bytearray_usetuint64le_auto_1 "ByteArray.usetUInt64LE._auto_1" = {
        let x_1 = c_l_bytearray_ugetuint32le_auto_1_closed_21();
        x_1
    } }
}
