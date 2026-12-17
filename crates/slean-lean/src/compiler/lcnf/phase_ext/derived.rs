//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instInhabitedDeclExt`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedDeclExt", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_decl_ext<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedSigExt`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedSigExt", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_sig_ext<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_0",
    world,
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_decl_ext_aux_1_red_arg_lam_0<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_1",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_decl_ext_aux_1_red_arg_lam_1<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    x_1.clone()
}
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_2",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_decl_ext_aux_1_red_arg_lam_2<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__2___CLOSED__1.get().clone();
    x_3
}
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_3",
    boxed,
    types(x0 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_decl_ext_aux_1_red_arg_lam_3<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_0",
    world,
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_sig_ext_aux_1_red_arg_lam_0<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_1",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_sig_ext_aux_1_red_arg_lam_1<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    x_1.clone()
}
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_2",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_sig_ext_aux_1_red_arg_lam_2<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___LAM__2___CLOSED__1.get().clone();
    x_3
}
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_3",
    boxed,
    types(x0 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_inhabited_sig_ext_aux_1_red_arg_lam_3<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
}
lean_obj::import! {
    pap fn pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedDeclExt___aux__1___redArg___lam__0___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedDeclExt___aux__1___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedDeclExt___aux__1___redArg___lam__2___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedDeclExt___aux__1___redArg___lam__3___boxed" / 1;
    pap fn pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedSigExt___aux__1___redArg___lam__0___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedSigExt___aux__1___redArg___lam__1___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedSigExt___aux__1___redArg___lam__2___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instInhabitedSigExt___aux__1___redArg___lam__3___boxed" / 1;
    pap fn pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnvExtension_default___redArg___lam__0___boxed" / 1;
}
lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabiteddeclext_aux_1_redarg_lam_3_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
        i2_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__4.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_7
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._aux_1._redArg._lam_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___LAM__2___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedDeclExt._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__5.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_1_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instinhabitedsigext_aux_1_redarg_lam_3_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLEXT___AUX__1___REDARG___CLOSED__4.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(),
        x_1.clone()], 0).finish();
    x_7
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___LAM__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._aux_1._redArg._lam_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___LAM__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___LAM__2___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedSigExt._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGEXT___AUX__1___REDARG___CLOSED__4.get().clone();
        i1_2 };
    x_1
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
}
