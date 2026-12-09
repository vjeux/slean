//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Basic.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the predefinition helpers (attribute filtering, metavariable
//! instantiation, level parameters, `let`-to-`have`, recursive-call checks, `RecApp` erasure).
//! Adding and compiling declarations (`addAsAxiom`, `addNonRec`, `addAndCompile*`),
//! `fixLevelParams`, `checkCodomainsLevel` and `shareCommonPreDefs` stay compiled for now.

use crate::options::{get_bool_option, name_of};
use lean_calls::lean::elab::pre_definition::basic as aux;
use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{InhabitedApi, Name};
use lean_types::lean::elab::decl_modifiers::ModifiersApi;
use lean_types::lean::elab::def_view::DefKind;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
use lean_types::lean::util::collect_level_params::StateApi as _;
use lean_types::monad::{CoreFamily, CoreM, MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

static CLEANUP_LET_TO_HAVE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["cleanup", "letToHave"]));

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `PreDefinition.filterAttrs preDef p`.
pub fn pre_definition_filter_attrs(pre_def: PreDefinition, p: Obj) -> PreDefinition {
    let modifiers = crate::decl_modifiers::modifiers_filter_attrs(pre_def.modifiers().clone(), p);
    pre_def.with_modifiers(modifiers)
}

/// `instantiateMVarsAtPreDecls preDefs`: the types and values with their metavariables
/// instantiated.
pub fn instantiate_mvars_at_pre_decls(
    m: &mut TermM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> Result<LArray<PreDefinition>> {
    use lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars;
    let mut out = Vec::with_capacity(pre_defs.len());
    for pre_def in pre_defs.iter() {
        let r#type = term_instantiate_mvars(m, pre_def.r#type().clone())?;
        let value = term_instantiate_mvars(m, pre_def.value().clone())?;
        out.push(pre_def.clone().with_type(r#type).with_value(value));
    }
    Ok(LArray::from_vec(out))
}

/// `levelMVarToParamTypesPreDecls preDefs`: the types' universe metavariables made parameters.
pub fn level_mvar_to_param_types_pre_decls(
    m: &mut TermM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> Result<LArray<PreDefinition>> {
    let mut out = Vec::with_capacity(pre_defs.len());
    for pre_def in pre_defs.iter() {
        let never = Closure::from_fn(1, |_| Obj::boxed(0));
        let r#type = crate::term::term_elab_m::level_mvar_to_param(
            m,
            pre_def.r#type().clone(),
            never.into_obj(),
        )?;
        out.push(pre_def.clone().with_type(r#type));
    }
    Ok(LArray::from_vec(out))
}

/// `getLevelParamsPreDecls preDefs scopeLevelNames allUserLevelNames`: the level parameters of the
/// types and values, sorted; an error for an unused explicit universe.
pub fn get_level_params_pre_decls(
    m: &mut TermM<'_>,
    pre_defs: &LArray<PreDefinition>,
    scope_level_names: &List<Name>,
    all_user_level_names: List<Name>,
) -> Result<List<Name>> {
    use lean_calls::lean::util::collect_level_params::{
        INST_INHABITED_STATE, collect_level_params,
    };
    let mut s = INST_INHABITED_STATE.get().default().clone();
    for pre_def in pre_defs.iter() {
        s = collect_level_params(s, pre_def.r#type().clone());
        s = collect_level_params(s, pre_def.value().clone());
    }
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::init::prelude::ExceptView;
    let r = crate::decl_util::sort_decl_level_params(
        scope_level_names,
        all_user_level_names,
        s.params(),
    );
    match r.view() {
        ExceptView::Error { a0: msg } => {
            let msg = lean_calls::lean::message::of_format(Format::text(msg.clone()));
            lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg)
                .map(|_| unreachable!("throwError returns no value"))
        }
        ExceptView::Ok { a0: level_params } => Ok(level_params.clone()),
        _ => unreachable!("Except has two constructors"),
    }
}

/// `applyAttributesOf preDefs applicationTime`.
pub fn apply_attributes_of(
    m: &mut TermM<'_>,
    pre_defs: &LArray<PreDefinition>,
    application_time: lean_types::lean::attributes::AttributeApplicationTime,
) -> Result<()> {
    for pre_def in pre_defs.iter() {
        crate::term::term_elab_m::apply_attributes_at(
            m,
            pre_def.decl_name().clone(),
            pre_def.modifiers().attrs().clone(),
            application_time,
        )?;
    }
    Ok(())
}

fn let_to_have_enabled(m: &MetaM<'_>) -> bool {
    let opts = lean_calls::lean::core_m::checked_options(m.inner().ctx());
    get_bool_option(&opts, CLEANUP_LET_TO_HAVE.get(), true)
}

/// `letToHaveValue preDef`: `Meta.letToHave` on the value of a definition, instance or
/// abbreviation that is neither unsafe nor a proof.
pub fn let_to_have_value(m: &mut MetaM<'_>, pre_def: PreDefinition) -> Result<PreDefinition> {
    let r = pre_def.r#ref().clone();
    crate::util::meta_with_ref(m, &r, |m| {
        if !let_to_have_enabled(m)
            || pre_def.modifiers().is_unsafe()
            || matches!(
                pre_def.kind(),
                DefKind::Theorem | DefKind::Example | DefKind::Opaque
            )
        {
            return Ok(pre_def);
        }
        if lean_calls::lean::meta::infer_type::is_prop(m, pre_def.r#type().clone())? {
            return Ok(pre_def);
        }
        let value = lean_calls::lean::meta::let_to_have::let_to_have(m, pre_def.value().clone())?;
        Ok(pre_def.with_value(value))
    })
}

/// `letToHaveType preDef`: `Meta.letToHave` on the type (but an example's).
pub fn let_to_have_type(m: &mut MetaM<'_>, pre_def: PreDefinition) -> Result<PreDefinition> {
    let r = pre_def.r#ref().clone();
    crate::util::meta_with_ref(m, &r, |m| {
        if !let_to_have_enabled(m) || pre_def.kind() == DefKind::Example {
            return Ok(pre_def);
        }
        let r#type = lean_calls::lean::meta::let_to_have::let_to_have(m, pre_def.r#type().clone())?;
        Ok(pre_def.with_type(r#type))
    })
}

/// `shouldGenCodeFor preDef`: neither a theorem nor noncomputable.
pub fn should_gen_code_for(pre_def: &PreDefinition) -> bool {
    pre_def.kind() != DefKind::Theorem
        && !crate::decl_modifiers::modifiers_is_noncomputable(pre_def.modifiers())
}

fn is_rec_fn_const(e: &Expr, rec_fn_names: &LArray<Name>) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => rec_fn_names.iter().any(|n| name_beq(n, decl_name)),
        _ => false,
    }
}

/// `containsRecFn recFnNames e`: whether `e` mentions a recursive function.
pub fn contains_rec_fn(rec_fn_names: LArray<Name>, e: &Expr) -> bool {
    let p = Closure::from_fn(1, move |args| {
        Obj::boxed(is_rec_fn_const(Expr::cast_ref(&args[0]), &rec_fn_names) as usize)
    });
    lean_calls::lean::util::find_expr::find_q(p.as_obj(), e)
        .get()
        .is_some()
}

/// `ensureNoRecFn recFnNames e`: an error at the first application of a recursive function.
pub fn ensure_no_rec_fn(m: &mut MetaM<'_>, rec_fn_names: LArray<Name>, e: Expr) -> Result<()> {
    if !contains_rec_fn(rec_fn_names.clone(), &e) {
        return Ok(());
    }
    let f = Closure::from_monadic_fn::<MetaFamily>(1, move |m, args| {
        let e = Expr::cast_ref(&args[0]).clone();
        if is_rec_fn_const(&lean_calls::lean::expr::get_app_fn(&e), &rec_fn_names) {
            let msg = lean_types::lean::message::MessageData::compose(
                lean_calls::lean::message::string_to_message_data(LString::new(
                    "unexpected occurrence of recursive application",
                )),
                lean_calls::lean::message::indent_expr(e),
            );
            return lean_calls::lean::elab::term::term_elab_m::meta_throw_error_at_throw_type_mismatch_error(m, msg).map_err(|e| e.into_obj());
        }
        Ok(Obj::boxed(0))
    });
    aux::for_each_expr_at_ensure_no_rec_fn(m, e, f.into_obj()).map(|_| ())
}

/// `eraseRecAppSyntaxExpr e`: the `RecApp` annotations with syntax removed.
pub fn erase_rec_app_syntax_expr(m: &mut CoreM<'_>, e: Expr) -> Result<Expr> {
    let p = Closure::from_fn(1, |args| {
        Obj::boxed(crate::rec_app_syntax::has_rec_app_syntax(Expr::cast_ref(&args[0])) as usize)
    });
    if lean_calls::lean::util::find_expr::find_q(p.as_obj(), &e)
        .get()
        .is_none()
    {
        return Ok(e);
    }
    let pre = Closure::from_monadic_fn::<CoreFamily>(1, |_m, _args| {
        Ok(TransformStep::r#continue(lean_types::Option::none()).into_obj())
    });
    let post = Closure::from_monadic_fn::<CoreFamily>(1, |_m, args| {
        let e = Expr::cast_ref(&args[0]).clone();
        let e = if crate::rec_app_syntax::has_rec_app_syntax(&e) {
            lean_calls::lean::expr::mdata_expr_bang(&e)
        } else {
            e
        };
        Ok(TransformStep::done(e).into_obj())
    });
    aux::core_transform_at_erase_rec_app_syntax_expr(m, e, pre.into_obj(), post.into_obj())
}

/// `eraseRecAppSyntax preDef`.
pub fn erase_rec_app_syntax(m: &mut CoreM<'_>, pre_def: PreDefinition) -> Result<PreDefinition> {
    let value = erase_rec_app_syntax_expr(m, pre_def.value().clone())?;
    Ok(pre_def.with_value(value))
}
