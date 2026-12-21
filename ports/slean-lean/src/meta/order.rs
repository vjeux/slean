//! Port of Lean v4.37.0's `src/Lean/Meta/Order.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: the instance and fixpoint builders of `partial_fixpoint` over chain-complete
//! partial orders (`CCPO`) and complete lattices.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::app_builder::mk_app_opt_m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::LArray;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_CCPO = "Lean.Order.CCPO";
    N_COMPLETE_LATTICE = "Lean.Order.CompleteLattice";
    N_INST_CCPO_PI = "Lean.Order.instCCPOPi";
    N_INST_COMPLETE_LATTICE_PI = "Lean.Order.instCompleteLatticePi";
    N_FIX = "Lean.Order.fix";
    N_LFP_MONOTONE = "Lean.Order.lfp_monotone";
    N_CCPO_TO_PARTIAL_ORDER = "Lean.Order.CCPO.toPartialOrder";
    N_COMPLETE_LATTICE_TO_PARTIAL_ORDER = "Lean.Order.CompleteLattice.toPartialOrder";
    N_INST_CCPO_PPROD = "Lean.Order.instCCPOPProd";
    N_INST_COMPLETE_LATTICE_PPROD = "Lean.Order.instCompleteLatticePProd";
}

fn is_app_of(e: &Expr, n: &Name) -> bool {
    matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn throw<T>(m: &mut MetaM<'_>, msg: crate::core::rt::message::MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn lambda1(m: &mut MetaM<'_>, x: &Expr, b: Expr) -> R<Expr> {
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(vec![x.clone()]),
        b,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

/// `mkInstPiOfInstForall x inst`.
pub fn mk_inst_pi_of_inst_forall(m: &mut MetaM<'_>, x: &Expr, inst: &Expr) -> R<Expr> {
    let t = m.infer_type(inst.clone())?;
    if is_app_of(&t, N_CCPO.get()) {
        let xt = m.infer_type(x.clone())?;
        let f = lambda1(m, x, inst.clone())?;
        return mk_app_opt_m(m, N_INST_CCPO_PI.get(), &[Some(xt), None, Some(f)]);
    }
    let t = m.infer_type(inst.clone())?;
    if is_app_of(&t, N_COMPLETE_LATTICE.get()) {
        let xt = m.infer_type(x.clone())?;
        let f = lambda1(m, x, inst.clone())?;
        return mk_app_opt_m(
            m,
            N_INST_COMPLETE_LATTICE_PI.get(),
            &[Some(xt), None, Some(f)],
        );
    }
    throw(
        m,
        m!("mkInstPiOfInstForall: unexpected type of ", inst.clone()),
    )
}

/// `mkInstPiOfInstsForall xs inst`.
pub fn mk_inst_pi_of_insts_forall(m: &mut MetaM<'_>, xs: &[Expr], inst: &Expr) -> R<Expr> {
    let mut inst = inst.clone();
    for x in xs.iter().rev() {
        inst = mk_inst_pi_of_inst_forall(m, x, &inst)?;
    }
    Ok(inst)
}

/// `mkFixOfMonFun packedType packedInst f hmono` (Lean v4.38 `Lean/Meta/Order.lean`).
pub fn mk_fix_of_mon_fun(
    m: &mut MetaM<'_>,
    packed_type: &Expr,
    packed_inst: &Expr,
    f: Option<&Expr>,
    hmono: &Expr,
) -> R<Expr> {
    let t = m.infer_type(packed_inst.clone())?;
    if is_app_of(&t, N_CCPO.get()) {
        return mk_app_opt_m(
            m,
            N_FIX.get(),
            &[
                Some(packed_type.clone()),
                Some(packed_inst.clone()),
                f.cloned(),
                Some(hmono.clone()),
            ],
        );
    }
    let t = m.infer_type(packed_inst.clone())?;
    if is_app_of(&t, N_COMPLETE_LATTICE.get()) {
        return mk_app_opt_m(
            m,
            N_LFP_MONOTONE.get(),
            &[
                Some(packed_type.clone()),
                Some(packed_inst.clone()),
                f.cloned(),
                Some(hmono.clone()),
            ],
        );
    }
    throw(
        m,
        m!("mkFixOfMonFun: unexpected type of ", packed_inst.clone()),
    )
}

/// `toPartialOrder packedInst type`.
pub fn to_partial_order(m: &mut MetaM<'_>, packed_inst: &Expr, ty: Option<Expr>) -> R<Expr> {
    let t = m.infer_type(packed_inst.clone())?;
    if is_app_of(&t, N_CCPO.get()) {
        return mk_app_opt_m(
            m,
            N_CCPO_TO_PARTIAL_ORDER.get(),
            &[ty, Some(packed_inst.clone())],
        );
    }
    let t = m.infer_type(packed_inst.clone())?;
    if is_app_of(&t, N_COMPLETE_LATTICE.get()) {
        return mk_app_opt_m(
            m,
            N_COMPLETE_LATTICE_TO_PARTIAL_ORDER.get(),
            &[ty, Some(packed_inst.clone())],
        );
    }
    throw(
        m,
        m!(
            "getUnderlyingOrder: unexpected type of ",
            packed_inst.clone()
        ),
    )
}

/// `mkInstCCPOPProd inst₁ inst₂`.
pub fn mk_inst_ccpo_pprod(m: &mut MetaM<'_>, i1: &Expr, i2: &Expr) -> R<Expr> {
    mk_app_opt_m(
        m,
        N_INST_CCPO_PPROD.get(),
        &[None, None, Some(i1.clone()), Some(i2.clone())],
    )
}

/// `mkInstCompleteLatticePProd inst₁ inst₂`.
pub fn mk_inst_complete_lattice_pprod(m: &mut MetaM<'_>, i1: &Expr, i2: &Expr) -> R<Expr> {
    mk_app_opt_m(
        m,
        N_INST_COMPLETE_LATTICE_PPROD.get(),
        &[None, None, Some(i1.clone()), Some(i2.clone())],
    )
}

/// `mkPackedPPRodInstance insts`.
pub fn mk_packed_pprod_instance(m: &mut MetaM<'_>, insts: &[Expr]) -> R<Expr> {
    let mut types = Vec::with_capacity(insts.len());
    for i in insts {
        types.push(m.infer_type(i.clone())?);
    }
    if types.iter().all(|t| is_app_of(t, N_CCPO.get())) {
        return crate::meta::prod_n::gen_mk(m, |m, a, b| mk_inst_ccpo_pprod(m, a, b), insts);
    }
    if types.iter().all(|t| is_app_of(t, N_COMPLETE_LATTICE.get())) {
        return crate::meta::prod_n::gen_mk(
            m,
            |m, a, b| mk_inst_complete_lattice_pprod(m, a, b),
            insts,
        );
    }
    let types_md = crate::meta::app_builder::msg_exprs(&types);
    throw(
        m,
        m!(
            "mkPackedPPRoodInstance: unexpected types ",
            types_md,
            " of ",
            crate::meta::app_builder::msg_exprs(insts)
        ),
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    fn v(a: &LArray<Expr>) -> Vec<Expr> {
        a.iter().cloned().collect()
    }

    #[lean_obj::lean_export("Lean.Meta.mkInstPiOfInstForall", boxed)]
    pub fn mk_inst_pi_of_inst_forall(m: &mut MetaM<'_>, x: Expr, inst: Expr) -> R<Expr> {
        super::mk_inst_pi_of_inst_forall(m, &x, &inst)
    }
    #[lean_obj::lean_export("Lean.Meta.mkInstPiOfInstsForall", boxed)]
    pub fn mk_inst_pi_of_insts_forall(m: &mut MetaM<'_>, xs: LArray<Expr>, inst: Expr) -> R<Expr> {
        super::mk_inst_pi_of_insts_forall(m, &v(&xs), &inst)
    }
    #[lean_obj::lean_export("Lean.Meta.mkFixOfMonFun", boxed)]
    pub fn mk_fix_of_mon_fun(
        m: &mut MetaM<'_>,
        t: Expr,
        inst: Expr,
        f: Expr,
        hmono: Expr,
    ) -> R<Expr> {
        super::mk_fix_of_mon_fun(m, &t, &inst, Some(&f), &hmono)
    }
    #[lean_obj::lean_export("Lean.Meta.toPartialOrder", boxed)]
    pub fn to_partial_order(
        m: &mut MetaM<'_>,
        inst: Expr,
        ty: lean_types::Option<Expr>,
    ) -> R<Expr> {
        super::to_partial_order(m, &inst, ty.get().cloned())
    }
    #[lean_obj::lean_export("Lean.Meta.mkInstCCPOPProd", boxed)]
    pub fn mk_inst_ccpo_pprod(m: &mut MetaM<'_>, i1: Expr, i2: Expr) -> R<Expr> {
        super::mk_inst_ccpo_pprod(m, &i1, &i2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkInstCompleteLatticePProd", boxed)]
    pub fn mk_inst_complete_lattice_pprod(m: &mut MetaM<'_>, i1: Expr, i2: Expr) -> R<Expr> {
        super::mk_inst_complete_lattice_pprod(m, &i1, &i2)
    }
    #[lean_obj::lean_export("Lean.Meta.mkPackedPPRodInstance", boxed)]
    pub fn mk_packed_pprod_instance(m: &mut MetaM<'_>, insts: LArray<Expr>) -> R<Expr> {
        super::mk_packed_pprod_instance(m, &v(&insts))
    }
}
