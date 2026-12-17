//! Init/Data/FloatArray/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR28): the compiled lambdas of
//! `FloatArray`'s `GetElem` and `ToString` instances.

use lean_obj::{LFloatArray, Nat, Obj, Value};
use lean_types::{Boxed, BoxedApi as _, List, ListApi as _};

/// `instance : GetElem FloatArray Nat Float _`'s `getElem xs i _` (`_lam_0`): `xs.get i`.
#[lean_obj::lean_export("FloatArray.instGetElemNatFloatLtSize._lam_0", erased = [2], boxed)]
pub fn float_array_get_elem_nat_lam(xs: &Obj, i: &Obj) -> f64 {
    let i = Nat::cast_ref(i)
        .to_small()
        .expect("an index below the size");
    LFloatArray::cast_ref(xs).as_slice()[i]
}

/// `instance : GetElem FloatArray USize Float _`'s `getElem xs i _` (`_lam_0`): `xs.uget i`.
#[lean_obj::lean_export("FloatArray.instGetElemUSizeFloatLtNatToNatSize._lam_0", erased = [2], boxed)]
pub fn float_array_get_elem_usize_lam(xs: &Obj, i: usize) -> f64 {
    LFloatArray::cast_ref(xs).as_slice()[i]
}

/// `instance : ToString FloatArray := ⟨fun ds => ds.toList.toString⟩` (`_lam_0`, over the closed
/// `ToString Float` instance).
#[lean_obj::lean_export("instToStringFloatArray._lam_0", boxed)]
pub fn inst_to_string_float_array_lam(inst: Obj, ds: &Obj) -> Obj {
    let l = List::from_vec(
        LFloatArray::cast_ref(ds)
            .as_slice()
            .iter()
            .map(|&x| Boxed::new(x).into_obj())
            .collect(),
    );
    crate::core_data::init::data::to_string::extra::list_to_string(
        lean_types::init::data::to_string::basic::ToString::from_obj(inst),
        l,
    )
    .into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_lean_mk_empty_float_array(a0: &lean_obj::Obj) -> lean_obj::Obj = "lean_mk_empty_float_array";
        pap fn p_l_float_tostring_boxed_0() -> lean_obj::closure::Closure = "l_Float_toString___boxed" / 1;
        pap fn p_l_floatarray_instgetelemnatfloatltsize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_FloatArray_instGetElemNatFloatLtSize___lam__0___boxed" / 3;
        pap fn p_l_floatarray_instgetelemusizefloatltnattonatsize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_FloatArray_instGetElemUSizeFloatLtNatToNatSize___lam__0___boxed" / 3;
        pap fn p_l_insttostringfloatarray_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instToStringFloatArray___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.empty", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_empty "FloatArray.empty" = { let v284_x_1 = nat(0); f_lean_mk_empty_float_array(&v284_x_1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.get._auto_1", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_get_auto_1 "FloatArray.get._auto_1" = { c_l_floatarray_get_auto_1_closed_21() } }
    lean_obj::lean_const! { pub(crate) c_l_floatarray_get_auto_1_closed_0 "FloatArray.get._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_floatarray_get_auto_1_closed_1 "FloatArray.get._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_floatarray_get_auto_1_closed_2 "FloatArray.get._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_floatarray_get_auto_1_closed_21 "FloatArray.get._auto_1._closed_21" = {
        let v288_x_1 = s("get_elem_tactic");
        let v289_x_1 = f_l_lean_mkatom(v288_x_1.clone());
        let v289_x_2 = c_l_floatarray_get_auto_1_closed_5();
        let v290_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v289_x_2.clone()).push(v289_x_1.clone()));
        let v286_x_1 = s("tacticGet_elem_tactic");
        let v290_x_2 = f_l_lean_name_mkstr1(v286_x_1.clone());
        let v290_x_3 = boxed(2);
        let v291_x_1 = ctor(1, [v290_x_3.clone(), v290_x_2.clone(), v290_x_1.clone()], 0).finish();
        let v291_x_2 = c_l_floatarray_get_auto_1_closed_5();
        let v292_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v291_x_2.clone()).push(v291_x_1.clone()));
        let v301_x_1 = s("null");
        let v292_x_2 = f_l_lean_name_mkstr1(v301_x_1.clone());
        let v292_x_3 = boxed(2);
        let v293_x_1 = ctor(1, [v292_x_3.clone(), v292_x_2.clone(), v292_x_1.clone()], 0).finish();
        let v293_x_2 = c_l_floatarray_get_auto_1_closed_5();
        let v294_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v293_x_2.clone()).push(v293_x_1.clone()));
        let v299_x_1 = s("tacticSeq1Indented");
        let v299_x_2 = c_l_floatarray_get_auto_1_closed_2();
        let v299_x_3 = c_l_floatarray_get_auto_1_closed_1();
        let v299_x_4 = c_l_floatarray_get_auto_1_closed_0();
        let v294_x_2 = f_l_lean_name_mkstr4(v299_x_4.clone(), v299_x_3.clone(), v299_x_2.clone(), v299_x_1.clone());
        let v294_x_3 = boxed(2);
        let v295_x_1 = ctor(1, [v294_x_3.clone(), v294_x_2.clone(), v294_x_1.clone()], 0).finish();
        let v295_x_2 = c_l_floatarray_get_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v295_x_2.clone()).push(v295_x_1.clone()));
        let v297_x_1 = s("tacticSeq");
        let v297_x_2 = c_l_floatarray_get_auto_1_closed_2();
        let v297_x_3 = c_l_floatarray_get_auto_1_closed_1();
        let v297_x_4 = c_l_floatarray_get_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v297_x_4.clone(), v297_x_3.clone(), v297_x_2.clone(), v297_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_floatarray_get_auto_1_closed_5 "FloatArray.get._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.instEmptyCollection", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_instemptycollection "FloatArray.instEmptyCollection" = { c_l_floatarray_empty() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.instGetElemNatFloatLtSize", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_instgetelemnatfloatltsize "FloatArray.instGetElemNatFloatLtSize" = { obj(p_l_floatarray_instgetelemnatfloatltsize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.instGetElemUSizeFloatLtNatToNatSize", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_instgetelemusizefloatltnattonatsize "FloatArray.instGetElemUSizeFloatLtNatToNatSize" = {
        obj(p_l_floatarray_instgetelemusizefloatltnattonatsize_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.instInhabited", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_instinhabited "FloatArray.instInhabited" = { c_l_floatarray_empty() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.set._auto_1", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_set_auto_1 "FloatArray.set._auto_1" = { c_l_floatarray_get_auto_1_closed_21() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("FloatArray.uset._auto_1", module = "Init.Data.FloatArray.Basic")] pub c_l_floatarray_uset_auto_1 "FloatArray.uset._auto_1" = { c_l_floatarray_get_auto_1_closed_21() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringFloatArray", module = "Init.Data.FloatArray.Basic")] pub c_l_insttostringfloatarray "instToStringFloatArray" = { let v575_x_1 = obj(p_l_float_tostring_boxed_0()); obj(p_l_insttostringfloatarray_lam_0_boxed_1(v575_x_1.clone())) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
