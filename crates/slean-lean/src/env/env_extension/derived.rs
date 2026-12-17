//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedMapDeclarationExtension`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedMapDeclarationExtension", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_map_declaration_extension() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedMapDeclarationExtension.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedMapDeclarationExtension.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_map_declaration_extension_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_1", boxed)]
pub fn lean_inst_inhabited_map_declaration_extension_default_red_arg_lam_1(x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    x_1.clone()
}
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_2", boxed)]
pub fn lean_inst_inhabited_map_declaration_extension_default_red_arg_lam_2(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__1.get().clone();
    x_3
}
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_0",
    world,
    boxed
)]
pub fn lean_inst_inhabited_map_declaration_extension_default_red_arg_lam_0(_x_1: &lean_obj::Obj,
        _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_3`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_3", boxed)]
pub fn lean_inst_inhabited_map_declaration_extension_default_red_arg_lam_3(_x_1: &lean_obj::Obj) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.SimplePersistentEnvExtension.instInhabited`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.SimplePersistentEnvExtension.instInhabited", erased = [0, 1], boxed, red_arg(void), red_arg_boxed, types(x2 = "&lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_simple_persistent_env_extension_inst_inhabited<A3: lean_obj::Value>(_x_3: &A3) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___CLOSED__0.get().clone();
    x_4
}
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_0",
    world,
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_simple_persistent_env_extension_inst_inhabited_aux_1_red_arg_lam_0<A1: lean_obj::Value, A2: lean_obj::Value>(
        _x_1: &A1, _x_2: &A2) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_1",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_simple_persistent_env_extension_inst_inhabited_aux_1_red_arg_lam_1<A1: lean_obj::Value, A2: lean_obj::Value>(
        x_1: &A1, _x_2: &A2) -> lean_obj::Obj {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    x_1.clone()
}
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_2",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_simple_persistent_env_extension_inst_inhabited_aux_1_red_arg_lam_2<A1: lean_obj::Value, A2: lean_obj::Value>(
        _x_1: &A1, _x_2: &A2) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___LAM__2___CLOSED__0.get().clone();
    x_3
}
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_3",
    boxed,
    types(x0 = "&lean_obj::Obj")
)]
pub fn lean_simple_persistent_env_extension_inst_inhabited_aux_1_red_arg_lam_3<A1: lean_obj::Value>(
        _x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
}
lean_obj::import! {
    pap fn pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnvExtension_default___redArg___lam__0___boxed" / 1;
    pap fn pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0___boxed" / 3;
    pap fn pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___boxed" / 2;
    pap fn pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3___boxed" / 1;
    pap fn pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___boxed" / 3;
    pap fn pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___boxed" / 2;
    pap fn pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3___boxed" / 1;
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
/// `Lean.instInhabitedMapDeclarationExtension.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__4.get().clone();
        i1_2 };
    x_1
});
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedmapdeclarationextension_default_redarg_lam_3_boxed_0());
    x_1
});
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__4.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_7
});
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.instInhabitedMapDeclarationExtension.default._redArg._lam_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDMAPDECLARATIONEXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.registerSimplePersistentEnvExtension._redArg._lam_3._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_REGISTERSIMPLEPERSISTENTENVEXTENSION___REDARG___LAM__3___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_simplepersistentenvextension_instinhabited_aux_1_redarg_lam_3_boxed_0());
    x_1
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
        i2_2 };
    x_1
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__4.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_7
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._aux_1._redArg._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_REGISTERSIMPLEPERSISTENTENVEXTENSION___REDARG___LAM__3___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.SimplePersistentEnvExtension.instInhabited._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED___AUX__1___REDARG___CLOSED__5.get().clone();
        i1_2 };
    x_1
});
}
