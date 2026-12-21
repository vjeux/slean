//! Port of `Lean.Compiler.LCNF.Simp.SimpM` (`src/Lean/Compiler/LCNF/Simp/SimpM.lean`) at Lean's
//! ABI: the simplifier monad's operations over Lean's `Simp.Context` and `Simp.State` (the
//! `LcnfSimpM` handle). The Rust driver (`simp.rs`) keeps its own state in Rust maps; these are
//! the ports of the compiled entries.

use lean_obj::Value;
use lean_types::lean::compiler::lcnf::simp::simp_m::StateApi;
use lean_types::lean::exception::Exception;
use lean_types::monad::LcnfSimpM;

type Res<T> = Result<T, Exception>;

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    mod inst_paps {
        lean_obj::import! {
            pub pap fn get_subst() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0___boxed" / 8;
            pub pap fn modify_subst() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0___boxed" / 9;
        }
    }

    /// `instMonadFVarSubstSimpMPureFalse`: its `getSubst` (a closed term; a one-method class).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstSimpMPureFalse",
        module = "Lean.Compiler.LCNF.Simp.SimpM"
    )]
    pub fn inst_monad_fvar_subst_simp_m_pure_false() -> lean_obj::Obj {
        inst_paps::get_subst().into_obj()
    }

    /// `instMonadFVarSubstSimpMPureFalse._lam_0`: `getSubst`, `return (← get).subst`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstSimpMPureFalse._lam_0",
        via = "Lean.Compiler.LCNF.Simp.SimpM",
        boxed
    )]
    pub fn get_subst_lam(s: &mut LcnfSimpM<'_>) -> Res<lean_obj::Obj> {
        Ok(s.with_state(|st| st.subst().clone()))
    }

    /// `instMonadFVarSubstStateSimpMPure`: its `modifySubst` (a closed term; a one-method class).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstStateSimpMPure",
        module = "Lean.Compiler.LCNF.Simp.SimpM"
    )]
    pub fn inst_monad_fvar_subst_state_simp_m_pure() -> lean_obj::Obj {
        inst_paps::modify_subst().into_obj()
    }

    /// `instMonadFVarSubstStateSimpMPure._lam_0 f`: `modifySubst f`,
    /// `modify fun s => { s with subst := f s.subst }`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstStateSimpMPure._lam_0",
        via = "Lean.Compiler.LCNF.Simp.SimpM",
        boxed
    )]
    pub fn modify_subst_lam(s: &mut LcnfSimpM<'_>, f: lean_obj::Obj) -> Res<lean_obj::Obj> {
        s.state().update(|st| {
            let v = lean_obj::closure::Closure::cast_ref(&f).apply1(st.subst().clone());
            st.with_subst(v)
        });
        Ok(lean_obj::Obj::boxed(0))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_readert_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_ReaderT_instMonad___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed" / 7;
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed" / 9;
        pap fn p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed" / 10;
        pap fn p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed" / 12;
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.instMonadSimpM", module = "Lean.Compiler.LCNF.Simp.SimpM")] pub c_l_lean_compiler_lcnf_simp_instmonadsimpm "Lean.Compiler.LCNF.Simp.instMonadSimpM" = {
        let v82_x_1 = f_l_instmonadeio_redarg();
        let x_1 = f_l_statereft_x27_instmonad_redarg(v82_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0());
        let x_28 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0());
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_65 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_65.clone();
        let x_64 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_64.clone();
        let x_37 = f_l_readert_instmonad_redarg(x_36.clone());
        let x_38 = f_l_statereft_x27_instmonad_redarg(x_37.clone());
        let x_39 = x_38.ctor().expect("a constructor object").field(0).clone();
        let _x_40 = boxed(0);
        let x_42 = x_39.ctor().expect("a constructor object").field(0).clone();
        let x_43 = x_39.ctor().expect("a constructor object").field(2).clone();
        let x_44 = x_39.ctor().expect("a constructor object").field(3).clone();
        let x_45 = x_39.ctor().expect("a constructor object").field(4).clone();
        let _x_46 = boxed(0);
        let x_48 = obj(p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_0_boxed_0());
        let x_49 = obj(p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_1_boxed_0());
        let x_50 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_42.clone()));
        let x_51 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_42.clone()));
        let x_52 = ctor(0, [x_50.clone(), x_51.clone()], 0).finish();
        let x_53 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_45.clone()));
        let x_54 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_44.clone()));
        let x_55 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_43.clone()));
        let x_59 = ctor(0, [x_52.clone(), x_48.clone(), x_55.clone(), x_54.clone(), x_53.clone()], 0).finish();
        let x_56 = x_59.clone();
        let x_58 = ctor(0, [x_56.clone(), x_49.clone()], 0).finish();
        x_58.clone()
    } }
}
