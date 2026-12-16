//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/App.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `dsimp` on the arguments of an application, skipping proofs
//! and (unless configured) instances, as `ProofInstInfo` marks them.
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use crate::core::rt::views::ExprExt;
use crate::sym::alpha_share_builder::update_app_s;
#[allow(unused_imports)]
use crate::sym::d_simp::d_simp_m::{Res, dsimp, get_config, sym};
use crate::sym::proof_inst_info::get_proof_inst_info_of_expr_q;
use lean_obj::LArray;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::lean::meta::sym::sym_m::ProofInstArgInfo;
use lean_types::monad::DSimpM;
use lean_types::prelude::*;

/// `dsimpAppArgs e`: each argument of `e` simplified (not the head).
pub fn dsimp_app_args(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let num_args = e.get_app_num_args();
    if num_args == 0 {
        return Ok(DResult::rfl(false));
    }
    let f = e.get_app_fn().clone();
    // v4.37 first replaces an assigned metavariable head (spec 036 FR4).
    slean_version::if_ge_4_37! {
        if matches!(f.view(), lean_types::lean::expr::ExprView::Mvar { .. }) {
            if let Some(e2) =
                crate::sym::v437::instantiate_assigned_mvar_head_s_q(sym(d), e.clone())?.get()
            {
                return Ok(DResult::step(e2.clone(), false));
            }
        }
    }
    let info = get_proof_inst_info_of_expr_q(sym(d), &f)?;
    let args_info: Option<LArray<ProofInstArgInfo>> = info.get().map(|i| i.args_info().clone());
    go(d, &args_info, num_args, &e)
}

/// `dsimpAppArgs.go argsInfo? i e`: the first `i` arguments of `e`'s spine.
fn go(
    d: &mut DSimpM<'_>,
    args_info: &Option<LArray<ProofInstArgInfo>>,
    i: usize,
    e: &Expr,
) -> Res<DResult> {
    if i == 0 {
        return Ok(DResult::rfl(false));
    }
    let ExprView::App { r#fn: f, arg: a } = e.view() else {
        return crate::sym::d_simp::d_simp_m::panic_default(
            d,
            "PANIC at _private.Lean.Meta.Sym.DSimp.App.0.Lean.Meta.Sym.DSimp.dsimpAppArgs.go Lean.Meta.Sym.DSimp.App:52:24: unreachable code has been reached",
        );
    };
    let (f, a) = (f.clone(), a.clone());
    let fr = go(d, args_info, i - 1, &f)?;
    // `Config.instances` exists from v4.34 (DSimp is held on v4.33, spec 036).
    let simp_in_instances =
        slean_version::if_else_ge_4_34!({ get_config(d)?.instances() } else { false });
    let skip = match args_info {
        Some(ai) => match ai.get(i - 1) {
            Some(info) => info.is_proof() || (info.is_instance() && !simp_in_instances),
            None => false,
        },
        None => false,
    };
    let ar = if skip {
        DResult::rfl(false)
    } else {
        dsimp(d, a.clone())?
    };
    Ok(match (fr.view(), ar.view()) {
        (ResultView::Rfl { .. }, ResultView::Rfl { .. }) => DResult::rfl(false),
        (ResultView::Step { e_prime: f2, .. }, ResultView::Rfl { .. }) => {
            DResult::step(update_app_s(sym(d), e, f2.clone(), a)?, false)
        }
        (ResultView::Rfl { .. }, ResultView::Step { e_prime: a2, .. }) => {
            DResult::step(update_app_s(sym(d), e, f, a2.clone())?, false)
        }
        (ResultView::Step { e_prime: f2, .. }, ResultView::Step { e_prime: a2, .. }) => {
            DResult::step(update_app_s(sym(d), e, f2.clone(), a2.clone())?, false)
        }
        _ => unreachable!(),
    })
}
