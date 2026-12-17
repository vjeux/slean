//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/Reduce.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `Sym.Reduce`'s steps as `dsimp` procedures, and `unfold`.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::views::ExprExt;
use crate::sym::d_simp::d_simp_m::{Res, meta, sym};
use crate::sym::reduce::{
    reduce_beta_q, reduce_matcher_app_q, reduce_proj_app_q, reduce_zeta_delta_q, reduce_zeta_q,
};
use crate::sym::sym_m::share_common;
use lean_containers::TreeSetExt;
use lean_containers::name::quick_cmp;
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::sym::d_simp::d_simp_m::Result as DResult;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::DSimpM;
use lean_types::prelude::*;

/// `ofReduce? r` (private): a step to the reduced term, `rfl` when nothing applied.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.DSimp.Reduce.0.Lean.Meta.Sym.DSimp.ofReduce?",
    boxed
)]
pub fn of_reduce_q(r: &LOption<Expr>) -> DResult {
    match r.get() {
        None => DResult::rfl(false),
        Some(e) => DResult::step(e.clone(), false),
    }
}

/// `beta e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.beta", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn beta(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_beta_q(sym(d), &e)?))
}

/// `zetaDelta s e`: the let-bound free variables of `s` unfolded at the head.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.zetaDelta", boxed, red_arg(x0, x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn zeta_delta(d: &mut DSimpM<'_>, s: TreeSet<FVarId>, e: Expr) -> Res<DResult> {
    let r = reduce_zeta_delta_q(sym(d), &e, |x| {
        s.contains(|a: &FVarId, b: &FVarId| quick_cmp(a.name(), b.name()), x)
    })?;
    Ok(of_reduce_q(&r))
}

/// `zetaDeltaAll e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.zetaDeltaAll", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn zeta_delta_all(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_zeta_delta_q(sym(d), &e, |_| true)?))
}

/// `zeta e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.zeta", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn zeta(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_zeta_q(sym(d), &e)?))
}

/// `dsimpProj e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.dsimpProj", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn dsimp_proj(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_proj_app_q(sym(d), &e)?))
}

/// `dsimpMatch e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.dsimpMatch", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn dsimp_match(d: &mut DSimpM<'_>, e: &Expr) -> Res<DResult> {
    Ok(of_reduce_q(&reduce_matcher_app_q(sym(d), e)?))
}

/// `unfold declNames e`: the applications of the definitions in `declNames` unfolded (one with
/// smart unfolding only when its recursion argument reduces, any other only when applied to
/// at least as many arguments as its leading lambdas).
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.unfold", boxed, red_arg(x0 borrowed, x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn unfold(
    d: &mut DSimpM<'_>,
    decl_names: &TreeSet<lean_types::init::prelude::Name>,
    e: Expr,
) -> Res<DResult> {
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return Ok(DResult::rfl(false));
    };
    if !decl_names.contains(quick_cmp, decl_name) {
        return Ok(DResult::rfl(false));
    }
    let env = meta(d).inner().env();
    if !crate::meta::whnf::exports::has_smart_unfolding_decl(env.clone(), decl_name.clone()) {
        let info = crate::env::environment::find_q(env, decl_name.clone(), false);
        let value = info.get().and_then(|i| {
            crate::data::vocab::declaration::value_q(i.clone(), false)
                .get()
                .cloned()
        });
        let Some(value) = value else {
            return Ok(DResult::rfl(false));
        };
        if crate::data::vocab::expr2::get_num_head_lambdas(&value)
            > lean_obj::Nat::small(e.get_app_num_args())
        {
            return Ok(DResult::rfl(false));
        }
    }
    let Some(e2) = crate::meta::whnf::exports::unfold_definition_q(meta(d), e, true)?
        .get()
        .cloned()
    else {
        return Ok(DResult::rfl(false));
    };
    Ok(DResult::step(share_common(sym(d), e2)?, false))
}
