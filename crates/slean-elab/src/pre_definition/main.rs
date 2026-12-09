//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Main.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the predefinition queries (`isNonRecursive`, `shouldUse*`) and
//! transformations (`setLevelMVarsAtPreDef`, `betaReduceLetRecApps`). `addPreDefinitions` and the
//! other phases stay compiled for now.

use lean_calls::lean::elab::pre_definition::main as aux;
use lean_calls::lean::expr::{get_app_args, get_app_fn, head_beta};
use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::termination_hint::{
    TerminationByApi, TerminationHintsApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::{Option as LOption, OptionApi};

type MetaResult<T> = Result<T, Exception>;

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `isNonRecursive preDef`: the value does not mention the definition.
pub fn is_non_recursive(pre_def: PreDefinition) -> bool {
    let n = pre_def.decl_name().clone();
    let p = Closure::from_fn(1, move |args| {
        let hit = matches!(Expr::cast_ref(&args[0]).view(), ExprView::Const { decl_name, .. } if name_beq(&n, decl_name));
        Obj::boxed(hit as usize)
    });
    lean_calls::lean::util::find_expr::find_q(p.as_obj(), pre_def.value())
        .get()
        .is_none()
}

/// `setLevelMVarsAtPreDef preDef`: lingering universe metavariables set to zero, for error
/// recovery.
pub fn set_level_mvars_at_pre_def(pre_def: PreDefinition) -> PreDefinition {
    if !lean_calls::lean::expr::expr_has_level_m_var(pre_def.value()) {
        return pre_def;
    }
    let f = Closure::from_fn(1, |args| {
        let l = Level::cast_ref(&args[0]);
        match l.view() {
            LevelView::Mvar { .. } => LOption::some(Level::zero()).into_obj(),
            _ => LOption::<Level>::none().into_obj(),
        }
    });
    let value =
        lean_calls::lean::util::replace_level::replace_level(f.into_obj(), pre_def.value().clone());
    pre_def.with_value(value)
}

fn is_rec_fn_const(e: &Expr, pre_defs: &LArray<PreDefinition>) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            pre_defs.iter().any(|p| name_beq(p.decl_name(), decl_name))
        }
        _ => false,
    }
}

/// `betaReduceLetRecApps preDefs`: `(fun .. => ..) d` with `d` an application of one of the
/// functions beta-reduced, so that the recursion modules can eliminate it.
pub fn beta_reduce_let_rec_apps(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> MetaResult<LArray<PreDefinition>> {
    let mut out = Vec::with_capacity(pre_defs.len());
    for pre_def in pre_defs.iter() {
        let pds = pre_defs.clone();
        let p = Closure::from_fn(1, move |args| {
            Obj::boxed(is_rec_fn_const(Expr::cast_ref(&args[0]), &pds) as usize)
        });
        if lean_calls::lean::util::find_expr::find_q(p.as_obj(), pre_def.value())
            .get()
            .is_none()
        {
            out.push(pre_def.clone());
            continue;
        }
        let pds = pre_defs.clone();
        let pre = Closure::from_monadic_fn::<MetaFamily>(1, move |_m, args| {
            let e = Expr::cast_ref(&args[0]).clone();
            let redex = matches!(e.view(), ExprView::App { .. })
                && matches!(get_app_fn(&e).view(), ExprView::Lam { .. })
                && get_app_args(e.clone())
                    .iter()
                    .all(|a| is_rec_fn_const(&get_app_fn(a), &pds));
            let step = if redex {
                TransformStep::visit(head_beta(e))
            } else {
                TransformStep::r#continue(LOption::none())
            };
            Ok(step.into_obj())
        });
        let post = Closure::from_monadic_fn::<MetaFamily>(1, |_m, args| {
            Ok(TransformStep::done(Expr::cast_ref(&args[0]).clone()).into_obj())
        });
        let value = aux::core_transform_at_beta_reduce_let_rec_apps(
            m,
            pre_def.value().clone(),
            pre.into_obj(),
            post.into_obj(),
        )?;
        out.push(pre_def.clone().with_value(value));
    }
    Ok(LArray::from_vec(out))
}

/// `shouldUseStructural preDefs`: some function asks for `termination_by structural`.
pub fn should_use_structural(pre_defs: &LArray<PreDefinition>) -> bool {
    pre_defs.iter().any(|p| {
        p.termination()
            .termination_by_q()
            .get()
            .is_some_and(|t| t.structural())
    })
}

/// `shouldUsePartialFixpoint preDefs`: some function is a `partial_fixpoint`.
pub fn should_use_partial_fixpoint(pre_defs: &LArray<PreDefinition>) -> bool {
    pre_defs
        .iter()
        .any(|p| p.termination().partial_fixpoint_q().get().is_some())
}

/// `shouldUseWF preDefs`: some function asks for `termination_by` (not structural) or
/// `decreasing_by`.
pub fn should_use_wf(pre_defs: &LArray<PreDefinition>) -> bool {
    pre_defs.iter().any(|p| {
        let t = p.termination();
        t.termination_by_q().get().is_some_and(|t| !t.structural())
            || t.decreasing_by_q().get().is_some()
    })
}
