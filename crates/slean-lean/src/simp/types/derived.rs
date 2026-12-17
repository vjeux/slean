//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Simp.instInhabitedMethods.default._lam_3`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedMethods.default._lam_3", world, boxed)]
pub fn lean_meta_simp_inst_inhabited_methods_default_lam_3(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj, _x_3: &lean_obj::Obj,
        _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj) -> lean_obj::Obj {
    let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_10.clone()], 0).finish();
    x_11
}
/// `Lean.Meta.Simp.instInhabitedMethods.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedMethods.default._lam_0", world, boxed)]
pub fn lean_meta_simp_inst_inhabited_methods_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj) -> lean_obj::Obj {
    let x_10: lean_obj::Obj = K_L_LEAN_TRANSFORMSTEP_TOSTEP___CLOSED__0.get().clone();
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_10.clone()], 0).finish();
    x_11
}
/// `Lean.Meta.Simp.instInhabitedMethods.default._lam_4`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedMethods.default._lam_4", world, boxed)]
pub fn lean_meta_simp_inst_inhabited_methods_default_lam_4(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj) -> lean_obj::Obj {
    let x_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_10.clone()], 0).finish();
    x_11
}
/// `Lean.Meta.Simp.instInhabitedMethods.default._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedMethods.default._lam_1", world, boxed)]
pub fn lean_meta_simp_inst_inhabited_methods_default_lam_1(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj, _x_3: &lean_obj::Obj,
        _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj) -> lean_obj::Obj {
    let x_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_11: u8 = 1u8;
    let mut x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_10.clone()], 1).finish();
    x_12.make_mut().expect("a new constructor").set_u8(0, x_11);
    let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_12.clone()], 0).finish();
    let x_14: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_13.clone()], 0).finish();
    x_14
}
/// `Lean.Meta.Simp.instInhabitedMethods.default._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedMethods.default._lam_2", world, boxed)]
pub fn lean_meta_simp_inst_inhabited_methods_default_lam_2(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj) -> lean_obj::Obj {
    let x_10: lean_obj::Obj = K_L_LEAN_META_SIMP_INSTINHABITEDMETHODS_DEFAULT___LAM__2___CLOSED__0.get().clone();
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_10.clone()], 0).finish();
    x_11
}
}
lean_types::lean_items! {
/// `Lean.Meta.Simp.instInhabitedMethods.default._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_SIMP_INSTINHABITEDMETHODS_DEFAULT___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(2, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.TransformStep.toStep._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_TRANSFORMSTEP_TOSTEP___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(2, [x_1.clone()], 0).finish();
    x_2
});
}
