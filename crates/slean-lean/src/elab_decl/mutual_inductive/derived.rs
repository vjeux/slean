//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Elab.Command.instInhabitedInductiveElabDescr.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instInhabitedInductiveElabDescr.default._lam_0",
    world,
    boxed
)]
pub fn lean_elab_command_inst_inhabited_inductive_elab_descr_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj) -> lean_obj::Obj {
    let x_10: lean_obj::Obj = K_L_LEAN_ELAB_COMMAND_INSTINHABITEDINDUCTIVEELABSTEP1_DEFAULT___LAM__0___CLOSED__0.get().clone();
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_10.clone()], 0).finish();
    x_11
}
/// `Lean.Elab.Command.instInhabitedInductiveElabStep1.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instInhabitedInductiveElabStep1.default._lam_0",
    world,
    boxed
)]
pub fn lean_elab_command_inst_inhabited_inductive_elab_step1_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj) -> lean_obj::Obj {
    let x_11: lean_obj::Obj = K_L_LEAN_ELAB_COMMAND_INSTINHABITEDINDUCTIVEELABSTEP1_DEFAULT___LAM__0___CLOSED__0.get().clone();
    let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_11.clone()], 0).finish();
    x_12
}
/// `Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_4`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_4",
    world,
    boxed
)]
pub fn lean_elab_command_inst_inhabited_inductive_elab_step2_default_lam_4(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj) -> lean_obj::Obj {
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_11
}
/// `Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_1",
    world,
    boxed
)]
pub fn lean_elab_command_inst_inhabited_inductive_elab_step2_default_lam_1(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj) -> lean_obj::Obj {
    let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_12
}
/// `Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_2",
    world,
    boxed
)]
pub fn lean_elab_command_inst_inhabited_inductive_elab_step2_default_lam_2(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj) -> lean_obj::Obj {
    let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_8
}
/// `Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instInhabitedInductiveElabStep2.default._lam_0",
    world,
    boxed
)]
pub fn lean_elab_command_inst_inhabited_inductive_elab_step2_default_lam_0(x_1: lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj,
        _x_7: &lean_obj::Obj) -> lean_obj::Obj {
    let x_9: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_9
}
}
lean_obj::global! {
    /// The constant `l_Lean_instInhabitedMessageData_default`.
    pub static G_L_LEAN_INSTINHABITEDMESSAGEDATA_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedMessageData_default";
}
lean_types::lean_items! {
/// `Lean.Elab.Command.instInhabitedInductiveElabStep1.default._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ELAB_COMMAND_INSTINHABITEDINDUCTIVEELABSTEP1_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_LEAN_INSTINHABITEDMESSAGEDATA_DEFAULT.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
}
