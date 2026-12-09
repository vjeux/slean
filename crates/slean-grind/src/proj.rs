//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Proj.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): `proj_i (ctor … a_i …) = a_i` for a projection whose argument's
//! class holds a constructor application.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; written for
//! export! (`ports.pending.txt` until the batch's landing gate).

use crate::handles::{Res, get_enode, meta, sym, trace_goal};
use lean_calls::lean::meta::app_builder::{mk_eq, mk_eq_refl, mk_expected_prop_hint};
use lean_calls::lean::meta::sym::sym_m::share_common;
use lean_calls::lean::meta::tactic::grind::types::{
    e_node_is_congr_root, get_root_e_node, grind_get_generation, grind_internalize, push_eq,
};
use lean_calls::lean::proj_fns::environment_get_projection_fn_info_q;
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_core::m;
use slean_sym::name;

name! {
    CLS_PROJ = "grind.debug.proj",
}

/// `e.getAppFn` and `e.getAppArgs`.
fn app_spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    (f.clone(), args)
}

fn is_app_of(e: &Expr, n: &lean_types::init::prelude::Name) -> bool {
    let (f, _) = app_spine(e);
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `propagateProjEq parent`.
pub fn propagate_proj_eq(g: &mut GoalM<'_>, parent: Expr) -> Res<()> {
    let (f, args) = app_spine(&parent);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(());
    };
    let env = slean_core::rt::core_m::CoreOps::env(crate::handles::core(g));
    let Some(info) = environment_get_projection_fn_info_q(env, decl_name.clone())
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let num_params = info.num_params().to_small().unwrap_or(usize::MAX);
    if num_params.checked_add(1) != Some(args.len()) {
        return Ok(());
    }
    if !e_node_is_congr_root(&get_enode(g, parent.clone())?) {
        return Ok(());
    }
    let arg = args.last().cloned().expect("an application");
    let ctor_node = get_root_e_node(g, arg.clone())?;
    let ctor = ctor_node.self_().clone();
    if !is_app_of(&ctor, info.ctor_name()) {
        return Ok(());
    }
    let parent_new = if arg.ptr_eq(&ctor) {
        parent.clone()
    } else {
        let parent_new = if ctor_node.heq_proofs() {
            let (_, ctor_args) = app_spine(&ctor);
            let params = ctor_args.iter().take(num_params).cloned();
            let t = Expr::app(params.fold(f.clone(), Expr::app), ctor.clone());
            share_common(sym(g), t)?
        } else {
            let ExprView::App { r#fn, .. } = parent.view() else {
                unreachable!("an application");
            };
            share_common(sym(g), Expr::app(r#fn.clone(), ctor.clone()))?
        };
        let generation = grind_get_generation(g, &parent)?;
        grind_internalize(g, parent_new.clone(), generation, LOption::none())?;
        parent_new
    };
    trace_goal(g, CLS_PROJ.get(), |_| Ok(m!(parent_new.clone())))?;
    let idx = info.num_params().add(info.i());
    let (_, ctor_args) = app_spine(&ctor);
    let Some(v) = idx.to_small().and_then(|i| ctor_args.get(i)).cloned() else {
        return Ok(());
    };
    let h = mk_eq_refl(meta(g), v.clone())?;
    let eq = mk_eq(meta(g), parent_new.clone(), v.clone())?;
    let h = mk_expected_prop_hint(h, eq);
    push_eq(g, parent_new, v, h)?;
    Ok(())
}

#[allow(dead_code)]
fn _uses(_: Nat) {}
