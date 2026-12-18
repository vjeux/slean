//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Elab.Do.instInhabitedDoElemCont.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoElemCont.default._lam_0", world, boxed)]
pub fn lean_elab_do_inst_inhabited_do_elem_cont_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj,
        _x_7: &lean_obj::Obj) -> lean_obj::Obj {
    let x_9: lean_obj::Obj = K_L_LEAN_ELAB_DO_INSTINHABITEDDOOPS_DEFAULT___LAM__0___CLOSED__0.get().clone();
    let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_9.clone()], 0).finish();
    x_10
}
/// `Lean.Elab.Do.instInhabitedDoOps.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoOps.default._lam_0", world, boxed)]
pub fn lean_elab_do_inst_inhabited_do_ops_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj, _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj, _x_8: &lean_obj::Obj) -> lean_obj::Obj {
    let x_e: lean_obj::Obj = K_L_LEAN_ELAB_DO_INSTINHABITEDDOOPS_DEFAULT___LAM__0___CLOSED__0.get().clone();
    lean_obj::Obj::new_ctor(1, [x_e.clone()], 0).finish()
}
/// `Lean.Elab.Do.instInhabitedDoOps.default._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoOps.default._lam_1", world, boxed)]
pub fn lean_elab_do_inst_inhabited_do_ops_default_lam_1(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj, _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj) -> lean_obj::Obj {
    let x_e: lean_obj::Obj = K_L_LEAN_ELAB_DO_INSTINHABITEDDOOPS_DEFAULT___LAM__0___CLOSED__0.get().clone();
    lean_obj::Obj::new_ctor(1, [x_e.clone()], 0).finish()
}
/// `Lean.Elab.Do.instInhabitedDoOps.default._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoOps.default._lam_2", boxed)]
pub fn lean_elab_do_inst_inhabited_do_ops_default_lam_2(_x_1: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}
/// `Lean.Elab.Do.instInhabitedDoOps.default._lam_3`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoOps.default._lam_3", world, boxed)]
pub fn lean_elab_do_inst_inhabited_do_ops_default_lam_3(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj, _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj, _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj, _x_11: &lean_obj::Obj) -> lean_obj::Obj {
    let x_e: lean_obj::Obj = K_L_LEAN_ELAB_DO_INSTINHABITEDDOOPS_DEFAULT___LAM__0___CLOSED__0.get().clone();
    lean_obj::Obj::new_ctor(1, [x_e.clone()], 0).finish()
}
/// `Lean.Elab.Do.instInhabitedDoOps.default._lam_4`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoOps.default._lam_4", world, boxed)]
pub fn lean_elab_do_inst_inhabited_do_ops_default_lam_4(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj, _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj, _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj) -> lean_obj::Obj {
    let x_e: lean_obj::Obj = K_L_LEAN_ELAB_DO_INSTINHABITEDDOOPS_DEFAULT___LAM__0___CLOSED__0.get().clone();
    lean_obj::Obj::new_ctor(1, [x_e.clone()], 0).finish()
}
}
lean_obj::global! {
    /// The constant `l_Lean_instInhabitedMessageData_default`.
    pub static G_L_LEAN_INSTINHABITEDMESSAGEDATA_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedMessageData_default";
}
lean_types::lean_items! {
/// `Lean.Elab.Do.instInhabitedDoOps.default._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ELAB_DO_INSTINHABITEDDOOPS_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_LEAN_INSTINHABITEDMESSAGEDATA_DEFAULT.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
}
