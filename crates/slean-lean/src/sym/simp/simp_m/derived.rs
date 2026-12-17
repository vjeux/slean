//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Sym.Simp.instInhabitedMethods.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.instInhabitedMethods.default._lam_0", world, boxed)]
pub fn lean_meta_sym_simp_inst_inhabited_methods_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj, _x_7: &lean_obj::Obj,
        _x_8: &lean_obj::Obj, _x_9: &lean_obj::Obj, _x_10: &lean_obj::Obj) -> lean_obj::Obj {
    let x_12: lean_obj::Obj = K_L_LEAN_META_SYM_SIMP_INSTINHABITEDRESULT_DEFAULT___CLOSED__0.get().clone();
    let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_12.clone()], 0).finish();
    x_13
}
}
lean_types::lean_items! {
/// `Lean.Meta.Sym.Simp.instInhabitedResult.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_SYM_SIMP_INSTINHABITEDRESULT_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 0u8;
    let mut x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [], 2).finish();
    x_2.make_mut().expect("a new constructor").set_u8(0, x_1);
    x_2.make_mut().expect("a new constructor").set_u8(1, x_1);
    x_2
});
}
