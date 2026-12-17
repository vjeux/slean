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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_bytearray_beq_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_beq___boxed" / 2;
        pap fn p_l_bytearray_fastappend_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_fastAppend___boxed" / 2;
        pap fn p_l_bytearray_hash_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_hash___boxed" / 1;
        pap fn p_l_bytearray_instgetelemnatuint8ltsize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_instGetElemNatUInt8LtSize___lam__0___boxed" / 3;
        pap fn p_l_bytearray_instgetelemusizeuint8ltnatvaltofinsize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_instGetElemUSizeUInt8LtNatValToFinSize___lam__0___boxed" / 3;
        pap fn p_l_bytearray_instsizeofiterator_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_instSizeOfIterator___lam__0___boxed" / 1;
    }
    lean_obj::global! {
        pub static G_L_BYTEARRAY_EMPTY: lean_obj::Obj = "l_ByteArray_empty";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.get._auto_1", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_get_auto_1 "ByteArray.get._auto_1" = { c_l_bytearray_uget_auto_1_closed_21() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instAppend", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instappend "ByteArray.instAppend" = { obj(p_l_bytearray_fastappend_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instBEq", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instbeq "ByteArray.instBEq" = { obj(p_l_bytearray_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instEmptyCollection", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instemptycollection "ByteArray.instEmptyCollection" = { G_L_BYTEARRAY_EMPTY.get().clone() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instGetElemNatUInt8LtSize", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instgetelemnatuint8ltsize "ByteArray.instGetElemNatUInt8LtSize" = { obj(p_l_bytearray_instgetelemnatuint8ltsize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instGetElemUSizeUInt8LtNatValToFinSize", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instgetelemusizeuint8ltnatvaltofinsize "ByteArray.instGetElemUSizeUInt8LtNatValToFinSize" = {
        obj(p_l_bytearray_instgetelemusizeuint8ltnatvaltofinsize_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instHashable", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_insthashable "ByteArray.instHashable" = { obj(p_l_bytearray_hash_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instInhabited", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instinhabited "ByteArray.instInhabited" = { G_L_BYTEARRAY_EMPTY.get().clone() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instInhabitedIterator", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instinhabitediterator "ByteArray.instInhabitedIterator" = { c_l_bytearray_instinhabitediterator_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instInhabitedIterator.default", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instinhabitediterator_default "ByteArray.instInhabitedIterator.default" = {
        let v126_x_1 = nat(0);
        let v126_x_2 = G_L_BYTEARRAY_EMPTY.get().clone();
        ctor(0, [v126_x_2.clone(), v126_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instSizeOfIterator", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_instsizeofiterator "ByteArray.instSizeOfIterator" = { obj(p_l_bytearray_instsizeofiterator_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.set._auto_1", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_set_auto_1 "ByteArray.set._auto_1" = { c_l_bytearray_uget_auto_1_closed_21() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.uget._auto_1", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_uget_auto_1 "ByteArray.uget._auto_1" = { c_l_bytearray_uget_auto_1_closed_21() } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_uget_auto_1_closed_0 "ByteArray.uget._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_uget_auto_1_closed_1 "ByteArray.uget._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_uget_auto_1_closed_2 "ByteArray.uget._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_uget_auto_1_closed_21 "ByteArray.uget._auto_1._closed_21" = {
        let v137_x_1 = s("get_elem_tactic");
        let v138_x_1 = f_l_lean_mkatom(v137_x_1.clone());
        let v138_x_2 = c_l_bytearray_uget_auto_1_closed_5();
        let v139_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v138_x_2.clone()).push(v138_x_1.clone()));
        let v135_x_1 = s("tacticGet_elem_tactic");
        let v139_x_2 = f_l_lean_name_mkstr1(v135_x_1.clone());
        let v139_x_3 = boxed(2);
        let v140_x_1 = ctor(1, [v139_x_3.clone(), v139_x_2.clone(), v139_x_1.clone()], 0).finish();
        let v140_x_2 = c_l_bytearray_uget_auto_1_closed_5();
        let v141_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v140_x_2.clone()).push(v140_x_1.clone()));
        let v150_x_1 = s("null");
        let v141_x_2 = f_l_lean_name_mkstr1(v150_x_1.clone());
        let v141_x_3 = boxed(2);
        let v142_x_1 = ctor(1, [v141_x_3.clone(), v141_x_2.clone(), v141_x_1.clone()], 0).finish();
        let v142_x_2 = c_l_bytearray_uget_auto_1_closed_5();
        let v143_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v142_x_2.clone()).push(v142_x_1.clone()));
        let v148_x_1 = s("tacticSeq1Indented");
        let v148_x_2 = c_l_bytearray_uget_auto_1_closed_2();
        let v148_x_3 = c_l_bytearray_uget_auto_1_closed_1();
        let v148_x_4 = c_l_bytearray_uget_auto_1_closed_0();
        let v143_x_2 = f_l_lean_name_mkstr4(v148_x_4.clone(), v148_x_3.clone(), v148_x_2.clone(), v148_x_1.clone());
        let v143_x_3 = boxed(2);
        let v144_x_1 = ctor(1, [v143_x_3.clone(), v143_x_2.clone(), v143_x_1.clone()], 0).finish();
        let v144_x_2 = c_l_bytearray_uget_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v144_x_2.clone()).push(v144_x_1.clone()));
        let v146_x_1 = s("tacticSeq");
        let v146_x_2 = c_l_bytearray_uget_auto_1_closed_2();
        let v146_x_3 = c_l_bytearray_uget_auto_1_closed_1();
        let v146_x_4 = c_l_bytearray_uget_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v146_x_4.clone(), v146_x_3.clone(), v146_x_2.clone(), v146_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_uget_auto_1_closed_5 "ByteArray.uget._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.uset._auto_1", module = "Init.Data.ByteArray.Basic")] pub c_l_bytearray_uset_auto_1 "ByteArray.uset._auto_1" = { c_l_bytearray_uget_auto_1_closed_21() } }
}
