//! Port of Lean v4.38.0-rc2's `Lean.Elab.Deriving.Meta.ToExpr`
//! (`src/Lean/Elab/Deriving/Meta/ToExpr.lean`, Copyright Robin Arnez, Apache 2.0): the `ToExpr`
//! deriving handler, on the `Lean.Meta.Deriving` framework (`meta_util`).

use super::meta_util::{DCtx, DState, FieldHelperInfo};
use crate::meta::basic::MetaOps as _;
use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::{CommandM, MetaM, TermM};
use lean_types::prelude::*;

/// `deriveToExpr.toToLevelExpr u`: `toLevel.{u}`.
fn to_level_expr(m: &mut MetaM<'_>, d: &DCtx, s: &mut DState, u: &Level) -> MetaResult<Expr> {
    let us = List::from_vec(vec![u.clone()]);
    let inst = super::meta_util::synth_instance_deriving(
        m,
        d,
        s,
        Expr::r#const(super::dotted(&["Lean", "ToLevel"]), us.clone()),
    )?;
    Ok(Expr::app(
        Expr::r#const(super::dotted(&["Lean", "ToLevel", "toLevel"]), us),
        inst,
    ))
}

/// `deriveToExpr.toToExprExpr param`: `toTypeExpr param` for a type, else `toExpr param`.
fn to_expr_expr(m: &mut MetaM<'_>, d: &DCtx, s: &mut DState, param: &Expr) -> MetaResult<Expr> {
    use crate::core::rt::message::indent_expr;
    let ty = m.infer_type(param.clone())?;
    let w = m.whnf_r(ty.clone())?;
    if let ExprView::Sort { u } = w.view() {
        let Some(u) = crate::meta::dec_level::dec_level_q(m, u)? else {
            let msg = crate::m!(
                "Can't decrement level ",
                crate::core::rt::message::of_level(u),
                " for type",
                indent_expr(&ty)
            );
            return crate::meta::synth_instance::throw_error(m, msg);
        };
        let us = List::from_vec(vec![u]);
        let inst = super::meta_util::synth_instance_deriving(
            m,
            d,
            s,
            Expr::app(
                Expr::r#const(super::dotted(&["Lean", "ToExpr"]), us.clone()),
                param.clone(),
            ),
        )?;
        return Ok([param.clone(), inst].into_iter().fold(
            Expr::r#const(super::dotted(&["Lean", "ToExpr", "toTypeExpr"]), us),
            Expr::app,
        ));
    }
    let Some(u) = crate::meta::dec_level::get_dec_level_q(m, &ty)? else {
        let l = crate::meta::infer_type::get_level(m, &ty)?;
        let msg = crate::m!(
            "Can't decrement level ",
            crate::core::rt::message::of_level(&l),
            " for type",
            indent_expr(&ty)
        );
        return crate::meta::synth_instance::throw_error(m, msg);
    };
    let us = List::from_vec(vec![u]);
    let inst = super::meta_util::synth_instance_deriving(
        m,
        d,
        s,
        Expr::app(
            Expr::r#const(super::dotted(&["Lean", "ToExpr"]), us.clone()),
            ty.clone(),
        ),
    )?;
    Ok([ty, inst, param.clone()].into_iter().fold(
        Expr::r#const(super::dotted(&["Lean", "ToExpr", "toExpr"]), us),
        Expr::app,
    ))
}

/// `Expr.const name levels` applied with `Expr.app` to `args`.
fn const_app(name: Expr, levels: &Expr, args: &[Expr]) -> Expr {
    let app = |f: Expr, a: Expr| {
        [f, a].into_iter().fold(
            Expr::r#const(super::dotted(&["Lean", "Expr", "app"]), List::nil()),
            Expr::app,
        )
    };
    let res = [name, levels.clone()].into_iter().fold(
        Expr::r#const(super::dotted(&["Lean", "Expr", "const"]), List::nil()),
        Expr::app,
    );
    args.iter().cloned().fold(res, app)
}

/// `deriveToExpr`'s mutual block.
fn per_mutual_block(t: &mut TermM<'_>, d: &DCtx, s: &mut DState) -> MetaResult<bool> {
    let m = t.inner_mut();
    let mut levels = Vec::new();
    for u in d.ind_lparams.iter() {
        levels.push(to_level_expr(m, d, s, u)?);
    }
    let levels = crate::meta::app_builder::mk_list_lit(
        m,
        Expr::r#const(super::dotted(&["Lean", "Level"]), List::nil()),
        &levels,
    )?;
    let mut params = Vec::new();
    for p in &d.ind_params {
        params.push(to_expr_expr(m, d, s, p)?);
    }
    let (levels2, params2) = (levels.clone(), params.clone());
    let per_ctor = std::rc::Rc::new(std::cell::RefCell::new(Box::new(
        move |t: &mut TermM<'_>,
              d: &DCtx,
              s: &mut DState,
              _ival: &_,
              cval: &lean_types::lean::declaration::ConstructorVal,
              fields: &[Expr],
              _ctor_app: &Expr| {
            let m = t.inner_mut();
            let mut args = params2.clone();
            for f in fields {
                args.push(to_expr_expr(m, d, s, f)?);
            }
            let name = crate::data::vocab::to_expr::name_to_expr_aux(
                cval.to_constant_val().name().clone(),
            );
            Ok(const_app(name, &levels2, &args))
        },
    )
        as Box<super::meta_util::PerCtor<'_>>));
    super::meta_util::make_instances_using_ctor(t, d, s, &mut |t, d, s, input| {
        let field = &input.field_name;
        if field == &super::dotted(&["Lean", "ToExpr", "toExpr"]) {
            return Ok(super::meta_util::field_cases(input, per_ctor.clone()));
        }
        if field == &super::dotted(&["Lean", "ToExpr", "toTypeExpr"]) {
            let m = t.inner_mut();
            let f = crate::data::vocab::expr::get_app_fn(&input.type_app);
            let induct = crate::data::vocab::expr::const_name_bang(&f);
            let ind_info = match crate::meta::imports::environment_find_q(&m.env(), &induct)
                .as_ref()
                .map(|c| c.view())
            {
                Some(lean_types::lean::declaration::ConstantInfoView::InductInfo { val }) => {
                    val.clone()
                }
                _ => {
                    let msg = crate::m!(
                        "`",
                        crate::data::vocab::message_format::of_const_name_port(induct, false),
                        "` is not an inductive type"
                    );
                    return crate::meta::synth_instance::throw_error(m, msg);
                }
            };
            let all_args: Vec<Expr> =
                crate::data::vocab::expr::get_app_args(input.type_app.clone())
                    .iter()
                    .cloned()
                    .collect();
            let ni = ind_info
                .num_indices()
                .to_small()
                .unwrap_or(usize::MAX)
                .min(all_args.len());
            let mut args = params.clone();
            for a in &all_args[all_args.len() - ni..] {
                args.push(to_expr_expr(m, d, s, a)?);
            }
            let name = crate::data::vocab::to_expr::name_to_expr_aux(induct);
            return Ok(FieldHelperInfo::Inline(const_app(name, &levels, &args)));
        }
        let msg = crate::m!(
            "Internal error in deriving handler for `",
            crate::data::vocab::message_format::of_const_name_port(d.class_name.clone(), false),
            "`:\nUnhandled field `",
            crate::data::vocab::message_format::of_const_name_port(field.clone(), false),
            "`"
        );
        crate::meta::synth_instance::throw_error(t.inner_mut(), msg)
    })?;
    Ok(true)
}

/// `deriveToExpr declNames`.
#[lean_obj::lean_export("Lean.Meta.Deriving.deriveToExpr", boxed)]
pub fn derive_to_expr(c: &mut CommandM<'_>, decl_names: &LArray<Name>) -> MetaResult<bool> {
    crate::tactic::init_ports();
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    super::meta_util::mk_inductive_deriving_handler(
        c,
        &super::dotted(&["Lean", "ToExpr"]),
        per_mutual_block,
        &names,
    )
}
