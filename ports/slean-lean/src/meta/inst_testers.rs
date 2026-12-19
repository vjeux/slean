//! Port of Lean v4.36.0's `src/Lean/Meta/NatInstTesters.lean` and `src/Lean/Meta/IntInstTesters.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0) on SAFETY.md's safe API: whether an
//! instance is Lean's own `Nat`/`Int` instance, structurally (`Structural.*`: `let_expr` on the
//! instance, so an mvar-headed one is instantiated first) or up to reducible-and-instances
//! `isDefEq` (`DefEq.*`).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::expr_match::safe::app_args_m;
use crate::meta::imports::MetaResult;
use lean_types::init::meta_types::TransparencyMode;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_INT_INSTADD = "Int.instAdd";
    N_INT_INSTDIV = "Int.instDiv";
    N_INT_INSTDVD = "Int.instDvd";
    N_INT_INSTLEINT = "Int.instLEInt";
    N_INT_INSTLTINT = "Int.instLTInt";
    N_INT_INSTMOD = "Int.instMod";
    N_INT_INSTMUL = "Int.instMul";
    N_INT_INSTNATPOW = "Int.instNatPow";
    N_INT_INSTNEGINT = "Int.instNegInt";
    N_INT_INSTSUB = "Int.instSub";
    N_NAT_INSTANDOP = "Nat.instAndOp";
    N_NAT_INSTDIV = "Nat.instDiv";
    N_NAT_INSTDVD = "Nat.instDvd";
    N_NAT_INSTMOD = "Nat.instMod";
    N_INSTADDNAT = "instAddNat";
    N_INSTHADD = "instHAdd";
    N_INSTHANDOFANDOP = "instHAndOfAndOp";
    N_INSTHDIV = "instHDiv";
    N_INSTHMOD = "instHMod";
    N_INSTHMUL = "instHMul";
    N_INSTHPOW = "instHPow";
    N_INSTHSUB = "instHSub";
    N_INSTLENAT = "instLENat";
    N_INSTLTNAT = "instLTNat";
    N_INSTMULNAT = "instMulNat";
    N_INSTNATPOWNAT = "instNatPowNat";
    N_INSTOFNAT = "instOfNat";
    N_INSTOFNATNAT = "instOfNatNat";
    N_INSTPOWNAT = "instPowNat";
    N_INSTSUBNAT = "instSubNat";
}

/// `isDefEqI e inst`: `withImplicit <| isDefEq e inst` (Lean/Meta/Basic.lean), at `implicit`
/// transparency, which also unfolds `[implicit_reducible]` constants (not `instances`).
fn is_def_eq_i(m: &mut MetaM<'_>, e: &Expr, inst: Expr) -> R<bool> {
    m.with_transparency(is_def_eq_i_transparency(), |m| m.is_def_eq(e.clone(), inst))
}

/// `isDefEqI`'s transparency: `.implicit` from v4.36; v4.35 and earlier check at `.instances`
/// (`withReducibleAndInstances`), which leaves `[implicit_reducible]` constants folded
/// (spec 036 FR5: tests/lean/compat/v4_35/is_def_eq_i_transparency.lean).
pub(crate) fn is_def_eq_i_transparency() -> TransparencyMode {
    TransparencyMode::Implicit
}

/// `Lean.Meta.Structural`'s nat_structural testers.
pub mod nat_structural {
    use super::*;
    /// `Structural.isInstOfNatNat e`.
    pub fn is_inst_of_nat_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTOFNATNAT.get(), 1).is_some())
    }
    /// `Structural.isInstAddNat e`.
    pub fn is_inst_add_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTADDNAT.get(), 0).is_some())
    }
    /// `Structural.isInstSubNat e`.
    pub fn is_inst_sub_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTSUBNAT.get(), 0).is_some())
    }
    /// `Structural.isInstMulNat e`.
    pub fn is_inst_mul_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTMULNAT.get(), 0).is_some())
    }
    /// `Structural.isInstDivNat e`.
    pub fn is_inst_div_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_NAT_INSTDIV.get(), 0).is_some())
    }
    /// `Structural.isInstModNat e`.
    pub fn is_inst_mod_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_NAT_INSTMOD.get(), 0).is_some())
    }
    /// `Structural.isInstNatPowNat e`.
    pub fn is_inst_nat_pow_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTNATPOWNAT.get(), 0).is_some())
    }
    /// `Structural.isInstPowNat e`.
    pub fn is_inst_pow_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTPOWNAT.get(), 2) else {
            return Ok(false);
        };
        is_inst_nat_pow_nat(m, &a[1])
    }
    /// `Structural.isInstHAddNat e`.
    pub fn is_inst_h_add_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHADD.get(), 2) else {
            return Ok(false);
        };
        is_inst_add_nat(m, &a[1])
    }
    /// `Structural.isInstHSubNat e`.
    pub fn is_inst_h_sub_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHSUB.get(), 2) else {
            return Ok(false);
        };
        is_inst_sub_nat(m, &a[1])
    }
    /// `Structural.isInstHMulNat e`.
    pub fn is_inst_h_mul_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHMUL.get(), 2) else {
            return Ok(false);
        };
        is_inst_mul_nat(m, &a[1])
    }
    /// `Structural.isInstHDivNat e`.
    pub fn is_inst_h_div_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHDIV.get(), 2) else {
            return Ok(false);
        };
        is_inst_div_nat(m, &a[1])
    }
    /// `Structural.isInstHModNat e`.
    pub fn is_inst_h_mod_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHMOD.get(), 2) else {
            return Ok(false);
        };
        is_inst_mod_nat(m, &a[1])
    }
    /// `Structural.isInstHPowNat e`.
    pub fn is_inst_h_pow_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHPOW.get(), 3) else {
            return Ok(false);
        };
        is_inst_pow_nat(m, &a[2])
    }
    /// `Structural.isInstLTNat e`.
    pub fn is_inst_l_t_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTLTNAT.get(), 0).is_some())
    }
    /// `Structural.isInstLENat e`.
    pub fn is_inst_l_e_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTLENAT.get(), 0).is_some())
    }
    /// `Structural.isInstDvdNat e`.
    pub fn is_inst_dvd_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_NAT_INSTDVD.get(), 0).is_some())
    }
    /// `Structural.isInstAndOpNat e`.
    pub fn is_inst_and_op_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_NAT_INSTANDOP.get(), 0).is_some())
    }
    /// `Structural.isInstHAndNat e`.
    pub fn is_inst_h_and_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHANDOFANDOP.get(), 2) else {
            return Ok(false);
        };
        is_inst_and_op_nat(m, &a[1])
    }
}
/// `Lean.Meta.Structural`'s int_structural testers.
pub mod int_structural {
    use super::*;
    /// `Structural.isInstOfNatInt e`.
    pub fn is_inst_of_nat_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INSTOFNAT.get(), 1).is_some())
    }
    /// `Structural.isInstNegInt e`.
    pub fn is_inst_neg_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTNEGINT.get(), 0).is_some())
    }
    /// `Structural.isInstAddInt e`.
    pub fn is_inst_add_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTADD.get(), 0).is_some())
    }
    /// `Structural.isInstSubInt e`.
    pub fn is_inst_sub_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTSUB.get(), 0).is_some())
    }
    /// `Structural.isInstMulInt e`.
    pub fn is_inst_mul_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTMUL.get(), 0).is_some())
    }
    /// `Structural.isInstDivInt e`.
    pub fn is_inst_div_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTDIV.get(), 0).is_some())
    }
    /// `Structural.isInstModInt e`.
    pub fn is_inst_mod_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTMOD.get(), 0).is_some())
    }
    /// `Structural.isInstDvdInt e`.
    pub fn is_inst_dvd_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTDVD.get(), 0).is_some())
    }
    /// `Structural.isInstHAddInt e`.
    pub fn is_inst_h_add_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHADD.get(), 2) else {
            return Ok(false);
        };
        is_inst_add_int(m, &a[1])
    }
    /// `Structural.isInstHSubInt e`.
    pub fn is_inst_h_sub_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHSUB.get(), 2) else {
            return Ok(false);
        };
        is_inst_sub_int(m, &a[1])
    }
    /// `Structural.isInstHMulInt e`.
    pub fn is_inst_h_mul_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHMUL.get(), 2) else {
            return Ok(false);
        };
        is_inst_mul_int(m, &a[1])
    }
    /// `Structural.isInstHDivInt e`.
    pub fn is_inst_h_div_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHDIV.get(), 2) else {
            return Ok(false);
        };
        is_inst_div_int(m, &a[1])
    }
    /// `Structural.isInstHModInt e`.
    pub fn is_inst_h_mod_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHMOD.get(), 2) else {
            return Ok(false);
        };
        is_inst_mod_int(m, &a[1])
    }
    /// `Structural.isInstLTInt e`.
    pub fn is_inst_l_t_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTLTINT.get(), 0).is_some())
    }
    /// `Structural.isInstLEInt e`.
    pub fn is_inst_l_e_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTLEINT.get(), 0).is_some())
    }
    /// `Structural.isInstNatPowInt e`.
    pub fn is_inst_nat_pow_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        Ok(app_args_m(m, e, N_INT_INSTNATPOW.get(), 0).is_some())
    }
    /// `Structural.isInstPowInt e`.
    pub fn is_inst_pow_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTPOWNAT.get(), 2) else {
            return Ok(false);
        };
        is_inst_nat_pow_int(m, &a[1])
    }
    /// `Structural.isInstHPowInt e`.
    pub fn is_inst_h_pow_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        let Some(a) = app_args_m(m, e, N_INSTHPOW.get(), 3) else {
            return Ok(false);
        };
        is_inst_pow_int(m, &a[2])
    }
}
/// `Lean.Meta.DefEq`'s Nat testers.
pub mod nat_def_eq {
    use super::*;
    /// `DefEq.isInstAddNat e`.
    pub fn is_inst_add_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::nat_structural::is_inst_add_nat(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::NAT_MK_INST_ADD
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstHAddNat e`.
    pub fn is_inst_h_add_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::nat_structural::is_inst_h_add_nat(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::NAT_MK_INST_H_ADD
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstMulNat e`.
    pub fn is_inst_mul_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::nat_structural::is_inst_mul_nat(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::NAT_MK_INST_MUL
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstHMulNat e`.
    pub fn is_inst_h_mul_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::nat_structural::is_inst_h_mul_nat(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::NAT_MK_INST_H_MUL
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstLTNat e`.
    pub fn is_inst_l_t_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::nat_structural::is_inst_l_t_nat(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::NAT_MK_INST_LT
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstLENat e`.
    pub fn is_inst_l_e_nat(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::nat_structural::is_inst_l_e_nat(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::NAT_MK_INST_LE
                .get()
                .clone(),
        )
    }
}
/// `Lean.Meta.DefEq`'s Int testers.
pub mod int_def_eq {
    use super::*;
    /// `DefEq.isInstNegInt e`.
    pub fn is_inst_neg_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_neg_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            Expr::r#const(N_INT_INSTNEGINT.get().clone(), List::nil()),
        )
    }
    /// `DefEq.isInstAddInt e`.
    pub fn is_inst_add_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_add_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_ADD
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstHAddInt e`.
    pub fn is_inst_h_add_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_h_add_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_H_ADD
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstSubInt e`.
    pub fn is_inst_sub_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_sub_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_SUB
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstHSubInt e`.
    pub fn is_inst_h_sub_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_h_sub_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_H_SUB
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstMulInt e`.
    pub fn is_inst_mul_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_mul_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_MUL
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstHMulInt e`.
    pub fn is_inst_h_mul_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_h_mul_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_H_MUL
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstLTInt e`.
    pub fn is_inst_l_t_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_l_t_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_LT
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstLEInt e`.
    pub fn is_inst_l_e_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_l_e_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            crate::lean_globals::lean::expr::INT_MK_INST_LE
                .get()
                .clone(),
        )
    }
    /// `DefEq.isInstDvdInt e`.
    pub fn is_inst_dvd_int(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if super::int_structural::is_inst_dvd_int(m, e)? {
            return Ok(true);
        }
        is_def_eq_i(
            m,
            e,
            Expr::r#const(N_INT_INSTDVD.get().clone(), List::nil()),
        )
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Structural.isInstOfNatNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_of_nat_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_of_nat_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstAddNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_add_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_add_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstSubNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_sub_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_sub_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstMulNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_mul_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_mul_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstDivNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_div_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_div_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstModNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_mod_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_mod_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstNatPowNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_nat_pow_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_nat_pow_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstPowNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_pow_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_pow_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHAddNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_h_add_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_h_add_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHSubNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_h_sub_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_h_sub_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHMulNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_h_mul_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_h_mul_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHDivNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_h_div_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_h_div_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHModNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_h_mod_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_h_mod_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHPowNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_h_pow_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_h_pow_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstLTNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_l_t_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_l_t_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstLENat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_l_e_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_l_e_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstDvdNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_dvd_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_dvd_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstAndOpNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_and_op_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_and_op_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHAndNat", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn nat_s_is_inst_h_and_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_structural::is_inst_h_and_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstOfNatInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_of_nat_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_of_nat_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstNegInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_neg_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_neg_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstAddInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_add_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_add_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstSubInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_sub_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_sub_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstMulInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_mul_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_mul_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstDivInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_div_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_div_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstModInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_mod_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_mod_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstDvdInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_dvd_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_dvd_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHAddInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_h_add_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_h_add_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHSubInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_h_sub_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_h_sub_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHMulInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_h_mul_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_h_mul_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHDivInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_h_div_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_h_div_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHModInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_h_mod_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_h_mod_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstLTInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_l_t_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_l_t_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstLEInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_l_e_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_l_e_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstNatPowInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_nat_pow_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_nat_pow_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstPowInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_pow_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_pow_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Structural.isInstHPowInt", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn int_s_is_inst_h_pow_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_structural::is_inst_h_pow_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstAddNat", boxed)]
    pub fn nat_d_is_inst_add_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_def_eq::is_inst_add_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstHAddNat", boxed)]
    pub fn nat_d_is_inst_h_add_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_def_eq::is_inst_h_add_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstMulNat", boxed)]
    pub fn nat_d_is_inst_mul_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_def_eq::is_inst_mul_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstHMulNat", boxed)]
    pub fn nat_d_is_inst_h_mul_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_def_eq::is_inst_h_mul_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstLTNat", boxed)]
    pub fn nat_d_is_inst_l_t_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_def_eq::is_inst_l_t_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstLENat", boxed)]
    pub fn nat_d_is_inst_l_e_nat(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::nat_def_eq::is_inst_l_e_nat(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstNegInt", boxed)]
    pub fn int_d_is_inst_neg_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_neg_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstAddInt", boxed)]
    pub fn int_d_is_inst_add_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_add_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstHAddInt", boxed)]
    pub fn int_d_is_inst_h_add_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_h_add_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstSubInt", boxed)]
    pub fn int_d_is_inst_sub_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_sub_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstHSubInt", boxed)]
    pub fn int_d_is_inst_h_sub_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_h_sub_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstMulInt", boxed)]
    pub fn int_d_is_inst_mul_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_mul_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstHMulInt", boxed)]
    pub fn int_d_is_inst_h_mul_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_h_mul_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstLTInt", boxed)]
    pub fn int_d_is_inst_l_t_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_l_t_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstLEInt", boxed)]
    pub fn int_d_is_inst_l_e_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_l_e_int(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.DefEq.isInstDvdInt", boxed)]
    pub fn int_d_is_inst_dvd_int(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::int_def_eq::is_inst_dvd_int(m, &e)
    }
}
