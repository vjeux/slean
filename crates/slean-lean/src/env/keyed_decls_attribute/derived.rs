//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.KeyedDeclsAttribute.instInhabitedDef`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.instInhabitedDef", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_keyed_decls_attribute_inst_inhabited_def() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.KeyedDeclsAttribute.instInhabitedDef.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.instInhabitedDef.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_keyed_decls_attribute_inst_inhabited_def_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.KeyedDeclsAttribute.instInhabitedDef.default._redArg._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.KeyedDeclsAttribute.instInhabitedDef.default._redArg._lam_1",
    world,
    boxed
)]
pub fn lean_keyed_decls_attribute_inst_inhabited_def_default_red_arg_lam_1(_x_1: u8, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj) -> lean_obj::Obj {
    let x_7: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_7.clone()], 0).finish();
    x_8
}
/// `Lean.KeyedDeclsAttribute.instInhabitedDef.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.KeyedDeclsAttribute.instInhabitedDef.default._redArg._lam_0",
    world,
    boxed
)]
pub fn lean_keyed_decls_attribute_inst_inhabited_def_default_red_arg_lam_0(_x_1: u8, x_2: lean_obj::Obj,
        x_3: &lean_obj::Obj, x_4: &lean_obj::Obj) -> lean_obj::Obj {
    let x_6: lean_obj::Obj = call_l_lean_keyeddeclsattribute_evalidentkey(x_2.clone(), x_3, x_4);
    x_6
}
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.instInhabitedExtensionState", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_keyed_decls_attribute_inst_inhabited_extension_state() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_keyed_decls_attribute_inst_inhabited_extension_state_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_obj::import! {
    fn call_l_lean_keyeddeclsattribute_evalidentkey(a0: lean_obj::Obj, a1: &lean_obj::Obj,
        a2: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_KeyedDeclsAttribute_evalIdentKey";
    pap fn pap_l_lean_keyeddeclsattribute_instinhabiteddef_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_KeyedDeclsAttribute_instInhabitedDef_default___redArg___lam__0___boxed" / 5;
    pap fn pap_l_lean_keyeddeclsattribute_instinhabiteddef_default_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_KeyedDeclsAttribute_instInhabitedDef_default___redArg___lam__1___boxed" / 6;
}
lean_types::lean_items! {
/// `Lean.addTrace._at_._private.Lean.ExtraModUses.0.Lean.recordExtraModUseCore._at_.Lean.recordExtraModUseFromDecl._at_.Lean.KeyedDeclsAttribute.evalIdentKey.spec_0.spec_0.spec_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_ADDTRACE___AT___00__PRIVATE_LEAN_EXTRAMODUSES_0__LEAN_RECORDEXTRAMODUSECORE___AT___00LEAN_RECORDEXTRAMODUSEFROMDECL___AT___00LEAN_KEYEDDECLSATTRIBUTE_EVALIDENTKEY_SPEC__0_SPEC__0_SPEC__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lean.KeyedDeclsAttribute.instInhabitedDef.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___REDARG___CLOSED__2.get().clone();
        i1_2 };
    x_1
});
/// `Lean.KeyedDeclsAttribute.instInhabitedDef.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_keyeddeclsattribute_instinhabiteddef_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.KeyedDeclsAttribute.instInhabitedDef.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_keyeddeclsattribute_instinhabiteddef_default_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.KeyedDeclsAttribute.instInhabitedDef.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDDEF_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_ADDTRACE___AT___00__PRIVATE_LEAN_EXTRAMODUSES_0__LEAN_RECORDEXTRAMODUSECORE___AT___00LEAN_RECORDEXTRAMODUSEFROMDECL___AT___00LEAN_KEYEDDECLSATTRIBUTE_EVALIDENTKEY_SPEC__0_SPEC__0_SPEC__2___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_4.clone(), x_4.clone(), x_3.clone(), x_4.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_5
});
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__4.get().clone();
        i1_2 };
    x_1
});
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(16);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::replicate(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2.clone()).to_u64().expect("a small size") as usize,
        x_1.clone()));
    x_3
});
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_MKUNKNOWNIDENTIFIERMESSAGECORE___AT___00LEAN_MKUNKNOWNIDENTIFIERMESSAGE___AT___00LEAN_THROWUNKNOWNIDENTIFIERAT___AT___00LEAN_THROWUNKNOWNCONSTANTAT___AT___00LEAN_THROWUNKNOWNCONSTANT___AT___00LEAN_GETCONSTVAL___AT___00LEAN_MKCONSTWITHLEVELPARAMS___AT___00LEAN_ELAB_ADDCONSTINFO___AT___00LEAN_KEYEDDECLSATTRIBUTE_EVALIDENTKEY_SPEC__1_SPEC__4_SPEC__8_SPEC__11_SPEC__15_SPEC__17_SPEC__18_SPEC__19___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_3: u8 = 1u8;
    let mut x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 1).finish();
    x_4.make_mut().expect("a new constructor").set_u8(0, x_3);
    x_4
});
/// `Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_2.clone(), x_1.clone(), x_1.clone()],
        0).finish();
    x_4
});
/// `Lean.mkUnknownIdentifierMessageCore._at_.Lean.mkUnknownIdentifierMessage._at_.Lean.throwUnknownIdentifierAt._at_.Lean.throwUnknownConstantAt._at_.Lean.throwUnknownConstant._at_.Lean.getConstVal._at_.Lean.mkConstWithLevelParams._at_.Lean.Elab.addConstInfo._at_.Lean.KeyedDeclsAttribute.evalIdentKey.spec_1.spec_4.spec_8.spec_11.spec_15.spec_17.spec_18.spec_19._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_MKUNKNOWNIDENTIFIERMESSAGECORE___AT___00LEAN_MKUNKNOWNIDENTIFIERMESSAGE___AT___00LEAN_THROWUNKNOWNIDENTIFIERAT___AT___00LEAN_THROWUNKNOWNCONSTANTAT___AT___00LEAN_THROWUNKNOWNCONSTANT___AT___00LEAN_GETCONSTVAL___AT___00LEAN_MKCONSTWITHLEVELPARAMS___AT___00LEAN_ELAB_ADDCONSTINFO___AT___00LEAN_KEYEDDECLSATTRIBUTE_EVALIDENTKEY_SPEC__1_SPEC__4_SPEC__8_SPEC__11_SPEC__15_SPEC__17_SPEC__18_SPEC__19___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i3_2: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_MKEMPTYENTRIESARRAY___REDARG___CLOSED__0.get().clone();
        i3_2 };
    x_1
});
/// `Lean.PersistentHashMap.empty._at_.Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT_SPEC__0___REDARG___CLOSED__0.get().clone();
        i2_2 };
    x_1
});
/// `Lean.PersistentHashMap.empty._at_.Lean.KeyedDeclsAttribute.instInhabitedExtensionState.default.spec_0._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDEXTENSIONSTATE_DEFAULT_SPEC__0___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_MKUNKNOWNIDENTIFIERMESSAGECORE___AT___00LEAN_MKUNKNOWNIDENTIFIERMESSAGE___AT___00LEAN_THROWUNKNOWNIDENTIFIERAT___AT___00LEAN_THROWUNKNOWNCONSTANTAT___AT___00LEAN_THROWUNKNOWNCONSTANT___AT___00LEAN_GETCONSTVAL___AT___00LEAN_MKCONSTWITHLEVELPARAMS___AT___00LEAN_ELAB_ADDCONSTINFO___AT___00LEAN_KEYEDDECLSATTRIBUTE_EVALIDENTKEY_SPEC__1_SPEC__4_SPEC__8_SPEC__11_SPEC__15_SPEC__17_SPEC__18_SPEC__19___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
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
