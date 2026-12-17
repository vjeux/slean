//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedScopedEnvExtension`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedScopedEnvExtension", erased = [0, 2, 3], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_inst_inhabited_scoped_env_extension<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_5: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__0.get().clone();
        let i1_3: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_1_boxed_1(i1_1.clone()));
        let i1_4: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__1.get().clone();
        let i1_5: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__2.get().clone();
        let i1_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_7: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__3.get().clone();
        let i1_8: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__4.get().clone();
        let i1_9: u8 = 0u8; let i1_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let mut i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_6.clone(), i1_7.clone(), i1_2.clone(), i1_3.clone(),
        i1_4.clone(), i1_8.clone(), i1_5.clone(), i1_10.clone()], 2).finish(); i1_11.make_mut().expect(
        "a new constructor").set_u8(0, i1_9); i1_11.make_mut().expect("a new constructor").set_u8(1, i1_9);
        let i1_12: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__5.get().clone();
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_11.clone(), i1_12.clone()], 0).finish(); i1_13 };
    x_5
}
/// `Lean.instInhabitedScopedEnvExtension.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedScopedEnvExtension.default", erased = [0, 1, 2], types(x3 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_inst_inhabited_scoped_env_extension_default<A4: lean_obj::Value>(x_4: A4) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_4.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__0.get().clone();
        let i1_3: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_1_boxed_1(i1_1.clone()));
        let i1_4: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__1.get().clone();
        let i1_5: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__2.get().clone();
        let i1_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_7: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__3.get().clone();
        let i1_8: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__4.get().clone();
        let i1_9: u8 = 0u8; let i1_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let mut i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_6.clone(), i1_7.clone(), i1_2.clone(), i1_3.clone(),
        i1_4.clone(), i1_8.clone(), i1_5.clone(), i1_10.clone()], 2).finish(); i1_11.make_mut().expect(
        "a new constructor").set_u8(0, i1_9); i1_11.make_mut().expect("a new constructor").set_u8(1, i1_9);
        let i1_12: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__5.get().clone();
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_11.clone(), i1_12.clone()], 0).finish(); i1_13 };
    x_5
}
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedScopedEnvExtension.default._redArg._lam_1", boxed)]
pub fn lean_inst_inhabited_scoped_env_extension_default_red_arg_lam_1(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___LAM__1___CLOSED__0.get().clone();
    x_3
}
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedScopedEnvExtension.default._redArg._lam_2", boxed)]
pub fn lean_inst_inhabited_scoped_env_extension_default_red_arg_lam_2(_x_1: &lean_obj::Obj) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._lam_4`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.instInhabitedScopedEnvExtension.default._redArg._lam_4",
    world,
    boxed
)]
pub fn lean_inst_inhabited_scoped_env_extension_default_red_arg_lam_4(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedScopedEnvExtension.default._redArg._lam_0", boxed)]
pub fn lean_inst_inhabited_scoped_env_extension_default_red_arg_lam_0(x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    x_1.clone()
}
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedScopedEntries", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_scoped_env_extension_inst_inhabited_scoped_entries() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedScopedEntries.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_scoped_env_extension_inst_inhabited_scoped_entries_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.ScopedEnvExtension.instInhabitedStateStack`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedStateStack", erased = [0, 1, 2], red_arg(void), red_arg_boxed)]
pub fn lean_scoped_env_extension_inst_inhabited_state_stack() -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSTATESTACK_DEFAULT___CLOSED__0.get().clone();
    x_4
}
/// `Lean.ScopedEnvExtension.instInhabitedStateStack.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.ScopedEnvExtension.instInhabitedStateStack.default", erased = [0, 1, 2], red_arg(void), red_arg_boxed)]
pub fn lean_scoped_env_extension_inst_inhabited_state_stack_default() -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSTATESTACK_DEFAULT___CLOSED__0.get().clone();
    x_4
}
/// `Lean.instInhabitedScopedEnvExtension.default._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.instInhabitedScopedEnvExtension.default._redArg",
    types(x0 = "lean_obj::Obj")
)]
pub fn lean_inst_inhabited_scoped_env_extension_default_red_arg<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_1_boxed_1(x_1.clone()));
    let x_4: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__2.get().clone();
    let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_7: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__3.get().clone();
    let x_8: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__4.get().clone();
    let x_9: u8 = 0u8;
    let x_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let mut x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_7.clone(), x_2.clone(), x_3.clone(),
        x_4.clone(), x_8.clone(), x_5.clone(), x_10.clone()], 2).finish();
    x_11.make_mut().expect("a new constructor").set_u8(0, x_9);
    x_11.make_mut().expect("a new constructor").set_u8(1, x_9);
    let x_12: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__5.get().clone();
    let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_11.clone(), x_12.clone()], 0).finish();
    x_13
}
}
lean_obj::import! {
    pap fn pap_l_id_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_id___boxed" / 2;
    pap fn pap_l_instinhabitedeio_aux_1_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instInhabitedEIO___aux__1___boxed" / 4;
    pap fn pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnvExtension_default___redArg___lam__0___boxed" / 1;
    pap fn pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__0___boxed" / 2;
    pap fn pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__2___boxed" / 1;
    pap fn pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedScopedEnvExtension_default___redArg___lam__4___boxed" / 3;
    pap fn pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__0___boxed" / 4;
    pap fn pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_1_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__2___boxed" / 2;
    pap fn pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ScopedEnvExtension_instInhabitedDescr___redArg___lam__3___boxed" / 2;
}
lean_obj::global! {
    /// The constant `l_instInhabitedError`.
    pub static G_L_INSTINHABITEDERROR: lean_obj::Obj = "l_instInhabitedError";
}
lean_types::lean_items! {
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
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_4_boxed_0());
    x_1
});
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedscopedenvextension_default_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
        i2_2 };
    x_1
});
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___CLOSED__4.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_7
});
/// `Lean.instInhabitedScopedEnvExtension.default._redArg._lam_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDSCOPEDENVEXTENSION_DEFAULT___REDARG___LAM__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_EXPORTENTRIESFN___REDARG___CLOSED__0.get().clone();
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
/// `Lean.ScopedEnvExtension.exportEntriesFn._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_EXPORTENTRIESFN___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.ScopedEnvExtension.instInhabitedDescr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedDescr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedDescr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_scopedenvextension_instinhabiteddescr_redarg_lam_3_boxed_0());
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedDescr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_INSTINHABITEDERROR.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_instinhabitedeio_aux_1_boxed_3(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_1.clone()));
    x_2
});
/// `Lean.ScopedEnvExtension.instInhabitedDescr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_boxed_1(lean_obj::Obj::boxed(0)));
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedDescr._redArg._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedDescr._redArg._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDDESCR___REDARG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__4.get().clone();
        i1_2 };
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(16);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::replicate(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2.clone()).to_u64().expect("a small size") as usize,
        x_1.clone()));
    x_3
});
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_MKEMPTYENTRIESARRAY___REDARG___CLOSED__0.get().clone();
        i2_2 };
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.ScopedEnvExtension.instInhabitedScopedEntries.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_3: u8 = 1u8;
    let mut x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 1).finish();
    x_4.make_mut().expect("a new constructor").set_u8(0, x_3);
    x_4
});
/// `Lean.ScopedEnvExtension.instInhabitedStateStack.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSTATESTACK_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSTATESTACK_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.ScopedEnvExtension.instInhabitedStateStack.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSTATESTACK_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SCOPEDENVEXTENSION_INSTINHABITEDSCOPEDENTRIES_DEFAULT___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone(), x_2.clone()], 0).finish();
    x_3
});
}
