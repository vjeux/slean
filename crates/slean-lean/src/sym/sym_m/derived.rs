//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Sym.instInhabitedSymExtension`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Sym.instInhabitedSymExtension", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_sym_inst_inhabited_sym_extension() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.Sym.instInhabitedSymExtension.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Sym.instInhabitedSymExtension.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_sym_inst_inhabited_sym_extension_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.Sym.instInhabitedSymExtension.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.instInhabitedSymExtension.default._redArg._lam_0",
    world,
    boxed
)]
pub fn lean_meta_sym_inst_inhabited_sym_extension_default_red_arg_lam_0() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_2.clone()], 0).finish();
    x_3
}
}
lean_obj::import! {
    pap fn pap_l_lean_meta_sym_instinhabitedsymextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_instInhabitedSymExtension_default___redArg___lam__0___boxed" / 1;
}
lean_types::lean_items! {
/// `Lean.Meta.Sym.instInhabitedSymExtension.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Meta.Sym.instInhabitedSymExtension.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_meta_sym_instinhabitedsymextension_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.Meta.Sym.instInhabitedSymExtension.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Meta.Sym.instInhabitedSymExtension.default._redArg._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.Meta.Sym.instInhabitedSymExtension.default._redArg._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_SYM_INSTINHABITEDSYMEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
}
