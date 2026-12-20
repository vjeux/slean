//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedAttributeImpl.default._lam_1`: default `forwardedAttrs := fun _ => #[]`.
#[lean_obj::lean_export("Lean.instInhabitedAttributeImpl.default._lam_1", boxed)]
pub fn lean_inst_inhabited_attribute_impl_default_lam_1_fwd(_x_1: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new())
}
/// `Lean.instInhabitedAttributeImpl.default._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedAttributeImpl.default._lam_2", world, boxed)]
pub fn lean_inst_inhabited_attribute_impl_default_lam_1(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj, x_3: &lean_obj::Obj,
        x_4: &lean_obj::Obj) -> lean_obj::Obj {
    let x_6: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_7: lean_obj::Obj = K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__1.get().clone();
    let x_8: lean_obj::Obj = call_l_lean_messagedata_ofname(x_6.clone());
    let x_9: lean_obj::Obj = lean_obj::Obj::new_ctor(7, [x_7.clone(), x_8.clone()], 0).finish();
    let x_10: lean_obj::Obj = K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__3.get().clone();
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(7, [x_9.clone(), x_10.clone()], 0).finish();
    let x_12: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (x_11.clone(),
        x_3.clone(), x_4.clone(),); let i1_5: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(2).clone();
        let i1_6: lean_obj::Obj = { let (i2_1, i2_2, i2_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        i1_1.clone(), i1_2.clone(), i1_3.clone(),); let i2_5: lean_obj::Obj = st_ref_get(&i2_3);
        let i2_6: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(0).clone();
        let i2_7: lean_obj::Obj = i2_5.ctor().expect("a constructor").field(0).clone();
        let i2_8: lean_obj::Obj = i2_6.ctor().expect("a constructor").field(2).clone(); let i2_9: u8 = 0u8;
        let i2_10: lean_obj::Obj = call_l_lean_environment_setrecordingdeps(i2_7.clone(), i2_9);
        let i2_11: lean_obj::Obj = K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__2.get().clone();
        let i2_12: lean_obj::Obj = K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__5.get().clone();
        let i2_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i2_10.clone(), i2_11.clone(), i2_12.clone(), i2_8.clone()],
        0).finish(); let i2_14: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [i2_13.clone(), i2_1.clone()], 0).finish();
        let i2_15: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i2_14.clone()], 0).finish(); i2_15 };
        let i1_7: lean_obj::Obj = i1_6.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |mut i1_8: lean_obj::Obj, i1_9: u8| { let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [i1_5.clone(), i1_7.clone()], 0).finish(); let jp_2 = |i1_11: lean_obj::Obj| {  i1_11 };
        match i1_9 as usize { 0 => { i1_8.make_mut().expect("a constructor").set_tag(1, 1, 0); i1_8.make_mut().expect(
        "a constructor").set(0, i1_10.clone()); jp_2(
        i1_8.clone()) } 1 => { let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [i1_10.clone()], 0).finish(); jp_2(
        i1_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let i1_13: u8 = u8::from(
        !i1_6.is_exclusive()); match i1_13 as usize { 0 => {  jp_1(i1_6.clone(), i1_13) } 1 => {  jp_1(
        lean_obj::Obj::boxed(0), i1_13) } _ => unreachable!("a constructor the case lists") } };
    x_12
}
/// `Lean.instInhabitedAttributeImpl.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedAttributeImpl.default._lam_0", world, boxed)]
pub fn lean_inst_inhabited_attribute_impl_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj, _x_3: u8,
        _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj) -> lean_obj::Obj {
    let x_7: lean_obj::Obj = K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__0___CLOSED__0.get().clone();
    let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_7.clone()], 0).finish();
    x_8
}
/// `Lean.instInhabitedEnumAttributes`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnumAttributes", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_enum_attributes() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedEnumAttributes.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnumAttributes.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_enum_attributes_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedEnumAttributes.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnumAttributes.default._redArg._lam_0", world, boxed)]
pub fn lean_inst_inhabited_enum_attributes_default_red_arg_lam_0(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedEnumAttributes.default._redArg._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnumAttributes.default._redArg._lam_1", boxed)]
pub fn lean_inst_inhabited_enum_attributes_default_red_arg_lam_1(x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    x_1.clone()
}
/// `Lean.instInhabitedEnumAttributes.default._redArg._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnumAttributes.default._redArg._lam_2", boxed)]
pub fn lean_inst_inhabited_enum_attributes_default_red_arg_lam_2(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___LAM__2___CLOSED__1.get().clone();
    x_3
}
/// `Lean.instInhabitedParametricAttribute`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedParametricAttribute", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_parametric_attribute() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedParametricAttribute.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedParametricAttribute.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_parametric_attribute_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedParametricAttribute.default._redArg._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedParametricAttribute.default._redArg._lam_2", boxed)]
pub fn lean_inst_inhabited_parametric_attribute_default_red_arg_lam_2(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___LAM__2___CLOSED__1.get().clone();
    x_3
}
/// `Lean.instInhabitedParametricAttribute.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.instInhabitedParametricAttribute.default._redArg._lam_0",
    world,
    boxed
)]
pub fn lean_inst_inhabited_parametric_attribute_default_red_arg_lam_0(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedParametricAttribute.default._redArg._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedParametricAttribute.default._redArg._lam_1", boxed)]
pub fn lean_inst_inhabited_parametric_attribute_default_red_arg_lam_1(x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    x_1.clone()
}
/// `Lean.instInhabitedParametricAttribute.default._redArg._lam_3`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedParametricAttribute.default._redArg._lam_3", boxed)]
pub fn lean_inst_inhabited_parametric_attribute_default_red_arg_lam_3(_x_1: &lean_obj::Obj) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.instInhabitedTagAttribute.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedTagAttribute.default._lam_0", world, boxed)]
pub fn lean_inst_inhabited_tag_attribute_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedTagAttribute.default._lam_3`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedTagAttribute.default._lam_3", boxed)]
pub fn lean_inst_inhabited_tag_attribute_default_lam_3(_x_1: &lean_obj::Obj) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.instInhabitedTagAttribute.default._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedTagAttribute.default._lam_2", boxed)]
pub fn lean_inst_inhabited_tag_attribute_default_lam_2(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__2___CLOSED__1.get().clone();
    x_3
}
/// `Lean.instInhabitedTagAttribute.default._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedTagAttribute.default._lam_1", boxed)]
pub fn lean_inst_inhabited_tag_attribute_default_lam_1(x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    x_1.clone()
}
}
lean_obj::import! {
    fn call_l_lean_environment_setrecordingdeps(a0: lean_obj::Obj,
        a1: u8) -> lean_obj::Obj = "l_Lean_Environment_setRecordingDeps";
    fn call_l_lean_messagedata_ofname(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_MessageData_ofName";
    fn call_l_lean_stringtomessagedata(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_stringToMessageData";
    pap fn pap_l_lean_instinhabitedenumattributes_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed" / 3;
    pap fn pap_l_lean_instinhabitedenumattributes_default_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_instinhabitedenumattributes_default_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed" / 2;
    pap fn pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnvExtension_default___redArg___lam__0___boxed" / 1;
    pap fn pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed" / 3;
    pap fn pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed" / 2;
    pap fn pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed" / 1;
    pap fn pap_l_lean_instinhabitedtagattribute_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedTagAttribute_default___lam__3___boxed" / 1;
    fn st_ref_get(a0: &lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_get";
}
lean_obj::global! {
    /// The constant `l_Lean_instInhabitedAttributeImpl_default`.
    pub static G_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedAttributeImpl_default";
    /// The constant `l_Lean_instInhabitedMessageData_default`.
    pub static G_L_LEAN_INSTINHABITEDMESSAGEDATA_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedMessageData_default";
}
lean_types::lean_items! {
/// `Lean.addMessageContextPartial._at_.Lean.throwError._at_.Lean.instInhabitedAttributeImpl.default.spec_0.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i3_2: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_MKEMPTYENTRIESARRAY___REDARG___CLOSED__0.get().clone();
        i3_2 };
    x_1
});
/// `Lean.addMessageContextPartial._at_.Lean.throwError._at_.Lean.instInhabitedAttributeImpl.default.spec_0.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.addMessageContextPartial._at_.Lean.throwError._at_.Lean.instInhabitedAttributeImpl.default.spec_0.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_2.clone(), x_2.clone(), x_2.clone(), x_1.clone(),
        x_1.clone(), x_1.clone(), x_1.clone(), x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.addMessageContextPartial._at_.Lean.throwError._at_.Lean.instInhabitedAttributeImpl.default.spec_0.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(32);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone()], 0).finish();
    x_3
});
/// `Lean.addMessageContextPartial._at_.Lean.throwError._at_.Lean.instInhabitedAttributeImpl.default.spec_0.spec_0._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: usize = 5usize;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let _x_3: lean_obj::Obj = lean_obj::Obj::boxed(32);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    let x_5: lean_obj::Obj = K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__3.get().clone();
    let mut x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_5.clone(), x_4.clone(), x_2.clone(), x_2.clone()],
        8).finish();
    x_6.make_mut().expect("a new constructor").set_usize(0, x_1);
    x_6
});
/// `Lean.addMessageContextPartial._at_.Lean.throwError._at_.Lean.instInhabitedAttributeImpl.default.spec_0.spec_0._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__4.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_ADDMESSAGECONTEXTPARTIAL___AT___00LEAN_THROWERROR___AT___00LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_SPEC__0_SPEC__0___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
    x_4
});
/// `Lean.instInhabitedAttributeImpl.default._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_LEAN_INSTINHABITEDMESSAGEDATA_DEFAULT.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.instInhabitedAttributeImpl.default._lam_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Attribute `["));
    x_1
});
/// `Lean.instInhabitedAttributeImpl.default._lam_1._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = call_l_lean_stringtomessagedata(x_1.clone());
    x_2
});
/// `Lean.instInhabitedAttributeImpl.default._lam_1._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("]` cannot be erased"));
    x_1
});
/// `Lean.instInhabitedAttributeImpl.default._lam_1._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT___LAM__1___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = call_l_lean_stringtomessagedata(x_1.clone());
    x_2
});
/// `Lean.instInhabitedEnumAttributes.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__4.get().clone();
        i1_2 };
    x_1
});
/// `Lean.instInhabitedEnumAttributes.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedenumattributes_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.instInhabitedEnumAttributes.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedenumattributes_default_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.instInhabitedEnumAttributes.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedenumattributes_default_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.instInhabitedEnumAttributes.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___CLOSED__4.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_7
});
/// `Lean.instInhabitedEnumAttributes.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENUMATTRIBUTES_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.instInhabitedEnvExtension.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.instInhabitedEnvExtension.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 0u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let mut x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(),
        x_2.clone(), x_3.clone()], 1).finish();
    x_7.make_mut().expect("a new constructor").set_u8(0, x_1);
    x_7
});
/// `Lean.instInhabitedParametricAttribute.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__5.get().clone();
        i1_2 };
    x_1
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedparametricattribute_default_redarg_lam_3_boxed_0());
    x_1
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___CLOSED__4.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_7
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 0u8;
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___CLOSED__4.get().clone();
    let x_3: lean_obj::Obj = G_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT.get().clone();
    let mut x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_2.clone()], 1).finish();
    x_4.make_mut().expect("a new constructor").set_u8(0, x_1);
    x_4
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.instInhabitedParametricAttribute.default._redArg._lam_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___LAM__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPARAMETRICATTRIBUTE_DEFAULT___REDARG___LAM__2___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.instInhabitedTagAttribute.default._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_instinhabitedtagattribute_default_lam_3_boxed_0());
    x_1
});
/// `Lean.instInhabitedTagAttribute.default._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
        i2_2 };
    x_1
});
/// `Lean.instInhabitedTagAttribute.default._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.instInhabitedTagAttribute.default._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.instInhabitedTagAttribute.default._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.instInhabitedTagAttribute.default._lam_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT___LAM__2___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.PersistentHashMap.mkEmptyEntriesArray._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_PERSISTENTHASHMAP_MKEMPTYENTRIESARRAY___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(2);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(32);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::replicate(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2.clone()).to_u64().expect("a small size") as usize,
        x_1.clone()));
    x_3
});
}
