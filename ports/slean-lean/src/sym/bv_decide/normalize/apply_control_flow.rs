//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/ApplyControlFlow.lean`
//! (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the simprocs that push a function application
//! into the arms of an `ite` or a `cond` (`apply_ite`, `Bool.apply_cond`), and the discrimination
//! tree paths that select them for specific functions.

use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::discr_tree::types::{Key, KeyApi};
use lean_types::lean::meta::tactic::simp::types::{Step, StepApi};
use lean_types::monad::MetaSimpM;
use lean_types::prelude::*;

use crate::core::rt::trace::MetaStack;

type Res<T> = Result<T, Exception>;

crate::name! {
    ITE = "ite",
    APPLY_ITE = "apply_ite",
    COND = "cond",
    BOOL_APPLY_COND = "Bool.apply_cond",
}

/// `.continue`.
fn step_continue() -> Step {
    Step::r#continue(lean_types::Option::none())
}

/// `e.withApp fun fn args => …` up to the last argument: `fn` applied to all but the last
/// argument (`mkAppN fn args.pop`) and the last argument, when there is one.
fn split_last_arg(e: &Expr) -> Option<(Expr, Expr)> {
    let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(e.clone())
        .iter()
        .cloned()
        .collect();
    let (last, params) = args.split_last()?;
    let fn_app = params
        .iter()
        .fold(crate::data::vocab::expr::get_app_fn(e), |f, a| {
            Expr::app(f, a.clone())
        });
    Some((fn_app, last.clone()))
}

/// `applyIteSimproc e`: `f (ite c t e)` to `ite c (f t) (f e)`, by `apply_ite`.
pub fn apply_ite_simproc(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    let Some((fn_app, last)) = split_last_arg(e) else {
        return Ok(step_continue());
    };
    let Some(xs) = crate::meta::expr_match::safe::app_args(&last, ITE.get(), 5) else {
        return Ok(step_continue());
    };
    let [alpha, c, inst_dec, t, e] = <[Expr; 5]>::try_from(xs).expect("five arguments");
    let new_t = Expr::app(fn_app.clone(), t.clone());
    let new_e = Expr::app(fn_app.clone(), e.clone());
    let meta = m.meta_m_mut();
    let new_if = crate::meta::app_builder::mk_app_opt_m(
        meta,
        ITE.get(),
        &[
            None,
            Some(c.clone()),
            Some(inst_dec.clone()),
            Some(new_t),
            Some(new_e),
        ],
    )?;
    let proof = crate::meta::app_builder::mk_app_opt_m(
        meta,
        APPLY_ITE.get(),
        &[
            Some(alpha),
            None,
            Some(fn_app),
            Some(c),
            Some(inst_dec),
            Some(t),
            Some(e),
        ],
    )?;
    Ok(Step::visit(crate::simp::types::mk_result(
        new_if,
        Some(proof),
        true,
    )))
}

/// `applyCondSimproc e`: `f (cond c t e)` to `cond c (f t) (f e)`, by `Bool.apply_cond`.
pub fn apply_cond_simproc(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    let Some((fn_app, last)) = split_last_arg(e) else {
        return Ok(step_continue());
    };
    let Some(xs) = crate::meta::expr_match::safe::app_args(&last, COND.get(), 4) else {
        return Ok(step_continue());
    };
    let [alpha, c, t, e] = <[Expr; 4]>::try_from(xs).expect("four arguments");
    let new_t = Expr::app(fn_app.clone(), t.clone());
    let new_e = Expr::app(fn_app.clone(), e.clone());
    let meta = m.meta_m_mut();
    let new_cond = crate::meta::app_builder::mk_app_opt_m(
        meta,
        COND.get(),
        &[None, Some(c.clone()), Some(new_t), Some(new_e)],
    )?;
    let proof = crate::meta::app_builder::mk_app_opt_m(
        meta,
        BOOL_APPLY_COND.get(),
        &[Some(alpha), None, Some(fn_app), Some(c), Some(t), Some(e)],
    )?;
    Ok(Step::visit(crate::simp::types::mk_result(
        new_cond,
        Some(proof),
        true,
    )))
}

/// The path's three keys followed by `structParams + controlFlowParams - 1` stars (`Nat.fold`).
fn with_stars(keys: [Key; 3], stars: &Nat) -> LArray<Key> {
    let n = stars.to_small().expect("a small number of parameters");
    let mut path: Vec<Key> = Vec::with_capacity(3 + n);
    path.extend(keys);
    path.extend(std::iter::repeat_with(Key::star).take(n));
    LArray::from_vec(path)
}

/// `structParams + controlFlowParams - 1` (`Nat` subtraction).
fn star_count(type_params: &Nat, control_flow_params: &Nat) -> Nat {
    type_params.add(control_flow_params).sub(&Nat::small(1))
}

/// `mkApplyProjControlDiscrPath struct structParams projIdx controlFlow controlFlowParams`: for
/// `Prod.fst` and `ite`, the path `Prod.fst (ite (Prod _ _) _ _ _ _)`.
pub fn mk_apply_proj_control_discr_path(
    r#struct: Name,
    struct_params: Nat,
    proj_idx: Nat,
    control_flow: Name,
    control_flow_params: Nat,
) -> LArray<Key> {
    let stars = star_count(&struct_params, &control_flow_params);
    with_stars(
        [
            Key::proj(r#struct.clone(), proj_idx, Nat::small(0)),
            Key::r#const(control_flow, control_flow_params),
            Key::r#const(r#struct, struct_params),
        ],
        &stars,
    )
}

/// `mkApplyUnaryControlDiscrPath type typeParams constName controlFlow controlFlowParams`: for
/// `f`, `SomeType α β` and `ite`, the path `f (ite (SomeType _ _) _ _ _ _)`.
pub fn mk_apply_unary_control_discr_path(
    r#type: Name,
    type_params: Nat,
    const_name: Name,
    control_flow: Name,
    control_flow_params: Nat,
) -> LArray<Key> {
    let stars = star_count(&type_params, &control_flow_params);
    with_stars(
        [
            Key::r#const(const_name, Nat::small(1)),
            Key::r#const(control_flow, control_flow_params),
            Key::r#const(r#type, type_params),
        ],
        &stars,
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `applyIteSimproc e`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.applyIteSimproc",
    monad = MetaSimpM,
    boxed
)]
pub fn entry_apply_ite_simproc(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    apply_ite_simproc(m, &e)
}

/// `applyCondSimproc e`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.applyCondSimproc",
    monad = MetaSimpM,
    boxed
)]
pub fn entry_apply_cond_simproc(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    apply_cond_simproc(m, &e)
}

/// `mkApplyProjControlDiscrPath struct structParams projIdx controlFlow controlFlowParams`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.mkApplyProjControlDiscrPath")]
pub fn entry_mk_apply_proj_control_discr_path(
    r#struct: Name,
    struct_params: Nat,
    proj_idx: Nat,
    control_flow: Name,
    control_flow_params: Nat,
) -> LArray<Key> {
    mk_apply_proj_control_discr_path(
        r#struct,
        struct_params,
        proj_idx,
        control_flow,
        control_flow_params,
    )
}

/// `mkApplyUnaryControlDiscrPath type typeParams constName controlFlow controlFlowParams`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.mkApplyUnaryControlDiscrPath")]
pub fn entry_mk_apply_unary_control_discr_path(
    r#type: Name,
    type_params: Nat,
    const_name: Name,
    control_flow: Name,
    control_flow_params: Nat,
) -> LArray<Key> {
    mk_apply_unary_control_discr_path(
        r#type,
        type_params,
        const_name,
        control_flow,
        control_flow_params,
    )
}
