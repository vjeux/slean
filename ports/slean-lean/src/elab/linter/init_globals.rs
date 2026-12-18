//! Computed constants of slean-linter's modules (`Lean.Linter.Sets`): with them in Rust, the
//! modules initialize through `init!` steps instead of their compiled initializers (spec 016
//! FR37). Ported by kernel perf (`cargo xtask abi-verify --init-gaps` lists what is left).

use lean_obj::Obj;

/// `registerSet`'s `(ref : Name := by exact decl_name%)` (Linter/Sets.lean).
#[lean_obj::lean_export("Lean.Linter.registerSet._auto_1", module = "Lean.Linter.Sets")]
pub fn register_set_auto_1() -> Obj {
    crate::env::globals::by_exact_decl_name()
}

/// The closed constants of `Lean.Linter.Sets` (spec 016): `register_linter_set`'s syntax
/// (`«command_Register_linter_set_:=_»`, the parser description its `elab` declares), transcribed
/// from v4.37.0's IR by `cargo xtask const-check --emit`; each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_registerset_auto_1_closed_0 "Lean.Linter.registerSet._auto_1._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Linter.command_Register_linter_set_:=_", module = "Lean.Linter.Sets")] pub c_l_lean_linter_command_register_linter_set_x3a_x3d "Lean.Linter.«command_Register_linter_set_:=_»" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_25();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_0 "Lean.Linter.«command_Register_linter_set_:=_»._closed_0" = {
        let x_1 = s("Linter");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_1 "Lean.Linter.«command_Register_linter_set_:=_»._closed_1" = {
        let x_1 = s("command_Register_linter_set_:=_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_10 "Lean.Linter.«command_Register_linter_set_:=_»._closed_10" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_9();
        let x_2 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_6();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_11 "Lean.Linter.«command_Register_linter_set_:=_»._closed_11" = {
        let x_1 = s("register_linter_set");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_12 "Lean.Linter.«command_Register_linter_set_:=_»._closed_12" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_11();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_13 "Lean.Linter.«command_Register_linter_set_:=_»._closed_13" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_12();
        let x_2 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_10();
        let x_3 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_14 "Lean.Linter.«command_Register_linter_set_:=_»._closed_14" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_15 "Lean.Linter.«command_Register_linter_set_:=_»._closed_15" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_14();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_16 "Lean.Linter.«command_Register_linter_set_:=_»._closed_16" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_15();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_17 "Lean.Linter.«command_Register_linter_set_:=_»._closed_17" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_16();
        let x_2 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_13();
        let x_3 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_18 "Lean.Linter.«command_Register_linter_set_:=_»._closed_18" = {
        let x_1 = s(" := ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_19 "Lean.Linter.«command_Register_linter_set_:=_»._closed_19" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_18();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_2 "Lean.Linter.«command_Register_linter_set_:=_»._closed_2" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_1();
        let x_2 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_0();
        let x_3 = c_l_lean_linter_registerset_auto_1_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_20 "Lean.Linter.«command_Register_linter_set_:=_»._closed_20" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_19();
        let x_2 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_17();
        let x_3 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_21 "Lean.Linter.«command_Register_linter_set_:=_»._closed_21" = {
        let x_1 = s("many");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_22 "Lean.Linter.«command_Register_linter_set_:=_»._closed_22" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_21();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_23 "Lean.Linter.«command_Register_linter_set_:=_»._closed_23" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_16();
        let x_2 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_22();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_24 "Lean.Linter.«command_Register_linter_set_:=_»._closed_24" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_23();
        let x_2 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_20();
        let x_3 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_25 "Lean.Linter.«command_Register_linter_set_:=_»._closed_25" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_24();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_2();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_3 "Lean.Linter.«command_Register_linter_set_:=_»._closed_3" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_4 "Lean.Linter.«command_Register_linter_set_:=_»._closed_4" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_3();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_5 "Lean.Linter.«command_Register_linter_set_:=_»._closed_5" = {
        let x_1 = s("optional");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_6 "Lean.Linter.«command_Register_linter_set_:=_»._closed_6" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_7 "Lean.Linter.«command_Register_linter_set_:=_»._closed_7" = {
        let x_1 = s("docComment");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_8 "Lean.Linter.«command_Register_linter_set_:=_»._closed_8" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_7();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_9 "Lean.Linter.«command_Register_linter_set_:=_»._closed_9" = {
        let x_1 = c_l_lean_linter_command_register_linter_set_x3a_x3d_00_closed_8();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
}
