//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Grind.instInhabitedMethods.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedMethods.default._lam_0", world, boxed)]
pub fn lean_meta_grind_inst_inhabited_methods_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj, _x_11: &lean_obj::Obj) -> lean_obj::Obj {
    let x_13: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_14: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_13.clone()], 0).finish();
    x_14
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedSolverExtension", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_grind_inst_inhabited_solver_extension() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedSolverExtension.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_grind_inst_inhabited_solver_extension_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_1",
    world,
    boxed
)]
pub fn lean_meta_grind_inst_inhabited_solver_extension_default_red_arg_lam_1(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj, _x_11: &lean_obj::Obj,
        _x_12: &lean_obj::Obj) -> lean_obj::Obj {
    let x_14: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_15: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_14.clone()], 0).finish();
    x_15
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_4`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_4",
    world,
    boxed
)]
pub fn lean_meta_grind_inst_inhabited_solver_extension_default_red_arg_lam_4(x_1: u8, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj, _x_11: &lean_obj::Obj) -> lean_obj::Obj {
    let x_13: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_14: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_13.clone()], 0).finish();
    x_14
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_5`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_5",
    world,
    boxed
)]
pub fn lean_meta_grind_inst_inhabited_solver_extension_default_red_arg_lam_5(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj, _x_11: &lean_obj::Obj) -> lean_obj::Obj {
    let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_13
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_2",
    world,
    boxed
)]
pub fn lean_meta_grind_inst_inhabited_solver_extension_default_red_arg_lam_2() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_2.clone()], 0).finish();
    x_3
}
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_0",
    world,
    boxed
)]
pub fn lean_meta_grind_inst_inhabited_solver_extension_default_red_arg_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj, _x_11: &lean_obj::Obj,
        _x_12: &lean_obj::Obj) -> lean_obj::Obj {
    let x_14: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_15: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_14.clone()], 0).finish();
    x_15
}
}
lean_obj::import! {
    pap fn pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedSolverExtension_default___redArg___lam__0___boxed" / 13;
    pap fn pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedSolverExtension_default___redArg___lam__1___boxed" / 13;
    pap fn pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedSolverExtension_default___redArg___lam__2___boxed" / 1;
    pap fn pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedSolverExtension_default___redArg___lam__3___boxed" / 13;
    pap fn pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_4_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedSolverExtension_default___redArg___lam__4___boxed" / 12;
    pap fn pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_5_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instInhabitedSolverExtension_default___redArg___lam__5___boxed" / 12;
}
lean_types::lean_items! {
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__6.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_3_boxed_0());
    x_1
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 0u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_4_boxed_1(x_2.clone()));
    x_3
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_meta_grind_instinhabitedsolverextension_default_redarg_lam_5_boxed_1(x_1.clone()));
    x_2
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__4.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_6: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_7.clone(), x_6.clone(), x_5.clone(), x_4.clone(), x_4.clone(),
        x_3.clone(), x_2.clone(), x_3.clone(), x_1.clone()], 0).finish();
    x_8
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.Meta.Grind.instInhabitedSolverExtension.default._redArg._lam_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDSOLVEREXTENSION_DEFAULT___REDARG___LAM__2___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
}
