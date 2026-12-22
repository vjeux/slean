//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Reduce.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `Sym.Reduce`'s steps as simprocs, each proved by `Eq.refl` of
//! its result.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::sym::infer_type::mk_eq_refl;
use crate::sym::reduce::{
    reduce_beta_q, reduce_matcher_app_q, reduce_proj_app_q, reduce_zeta_delta_q, reduce_zeta_q,
};
use crate::sym::simp::simp_m::{Res, sym};
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{SimpM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::name::quick_cmp;

/// `ofReduce? r` (private): a step to the reduced term proved by `Eq.refl`, `rfl` when nothing
/// applied.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Reduce.0.Lean.Meta.Sym.Simp.ofReduce?",
    boxed
)]
pub fn of_reduce_q(s: &mut SymM<'_>, r: LOption<Expr>) -> Res<SResult> {
    let Some(e2) = r.get() else {
        return Ok(SResult::rfl(false, false));
    };
    let h = mk_eq_refl(s, e2.clone())?;
    Ok(SResult::step(e2.clone(), h, false, false))
}

/// `beta e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.beta", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn beta(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let r = reduce_beta_q(sym(d), &e)?;
    of_reduce_q(sym(d), r)
}

/// `zeta e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.zeta", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn zeta(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let r = reduce_zeta_q(sym(d), &e)?;
    of_reduce_q(sym(d), r)
}

/// `zetaDelta s e`: the let-bound free variables of `s` unfolded at the head.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.zetaDelta", boxed, red_arg(x0, x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn zeta_delta(d: &mut SimpM<'_>, s: TreeSet<FVarId>, e: Expr) -> Res<SResult> {
    let r = reduce_zeta_delta_q(sym(d), &e, |x| {
        s.contains(|a: &FVarId, b: &FVarId| quick_cmp(a.name(), b.name()), x)
    })?;
    of_reduce_q(sym(d), r)
}

/// `zetaDeltaAll e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.zetaDeltaAll", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn zeta_delta_all(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let r = reduce_zeta_delta_q(sym(d), &e, |_| true)?;
    of_reduce_q(sym(d), r)
}

/// `reduceProj e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.reduceProj", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn reduce_proj(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let r = reduce_proj_app_q(sym(d), &e)?;
    of_reduce_q(sym(d), r)
}

/// `reduceMatcher e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.reduceMatcher", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn reduce_matcher(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let r = reduce_matcher_app_q(sym(d), e)?;
    of_reduce_q(sym(d), r)
}
