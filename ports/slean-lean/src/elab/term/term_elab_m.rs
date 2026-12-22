//! Port of Lean v4.37.0's `src/Lean/Elab/Term/TermElabM.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the term elaborator's monad, its state accessors and the metavariable error
//! registry. The rest of the module stays compiled for now.

use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::elab::term::term_elab_m::{
    Context as TermContext, ContextApi, LetRecToLift, LevelMVarErrorInfo, LevelMVarErrorInfoApi,
    MVarErrorInfo, MVarErrorInfoApi, MVarErrorKind, MVarErrorKindApi, TermStateApi,
};
use lean_types::lean::elab::term::term_elab_m::{
    SavedContext, SavedContextApi, SyntheticMVarDecl, SyntheticMVarDeclApi, SyntheticMVarKindView,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::{ContextApi as _, StateApi as _};
use lean_types::lean::metavar_context::MetavarDecl;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption};

type TermResult<T> = Result<T, Exception>;

/// `getLevelNames`: the universe level names the user provided.
#[lean_obj::lean_export("Lean.Elab.Term.getLevelNames", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_level_names(m: &mut TermM<'_>) -> TermResult<List<Name>> {
    Ok(m.with_state(|s| s.level_names().clone()))
}

/// `getDeclName?`: the declaration being elaborated, if any.
#[lean_obj::lean_export("Lean.Elab.Term.getDeclName?", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_decl_name_q(m: &mut TermM<'_>) -> TermResult<LOption<Name>> {
    Ok(m.ctx().decl_name_q().clone())
}

/// `getLetRecsToLift`: the nested `let rec` declarations to lift.
#[lean_obj::lean_export("Lean.Elab.Term.getLetRecsToLift", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_let_recs_to_lift(m: &mut TermM<'_>) -> TermResult<List<LetRecToLift>> {
    Ok(m.with_state(|s| s.let_recs_to_lift().clone()))
}

/// `getMVarDecl mvarId`: the metavariable's declaration (Lean's panic when it is unknown).
#[lean_obj::lean_export("Lean.Elab.Term.getMVarDecl", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
pub fn get_mvar_decl(m: &mut TermM<'_>, mvar_id: MVarId) -> TermResult<MetavarDecl> {
    Ok(m.inner()
        .with_state(|s| crate::data::vocab::metavar_context::mctx_get_decl(s.mctx(), mvar_id)))
}

/// `setLevelNames levelNames`.
#[lean_obj::lean_export("Lean.Elab.Term.setLevelNames", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn set_level_names(m: &mut TermM<'_>, level_names: List<Name>) -> TermResult<()> {
    m.state().update(|s| s.with_level_names(level_names));
    Ok(())
}

/// `registerMVarErrorInfo mvarErrorInfo`: pushed on the error infos.
#[lean_obj::lean_export("Lean.Elab.Term.registerMVarErrorInfo", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn register_mvar_error_info(m: &mut TermM<'_>, info: MVarErrorInfo) -> TermResult<()> {
    m.state().update(|s| {
        let infos = List::cons(info, s.mvar_error_infos().clone());
        s.with_mvar_error_infos(infos)
    });
    Ok(())
}

/// `registerMVarErrorHoleInfo mvarId ref`.
#[lean_obj::lean_export("Lean.Elab.Term.registerMVarErrorHoleInfo", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn register_mvar_error_hole_info(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    r#ref: Syntax,
) -> TermResult<()> {
    register_mvar_error_info(m, MVarErrorInfo::mk(mvar_id, r#ref, MVarErrorKind::hole()))
}

/// `registerMVarErrorImplicitArgInfo mvarId ref app`: with the current local context.
#[lean_obj::lean_export("Lean.Elab.Term.registerMVarErrorImplicitArgInfo", boxed, red_arg(x0, x1, x2, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn register_mvar_error_implicit_arg_info(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    r#ref: Syntax,
    app: Expr,
) -> TermResult<()> {
    let lctx = m.inner().ctx().lctx().clone();
    let kind = MVarErrorKind::implicit_arg(lctx, app);
    register_mvar_error_info(m, MVarErrorInfo::mk(mvar_id, r#ref, kind))
}

/// `registerMVarErrorCustomInfo mvarId ref msgData`.
#[lean_obj::lean_export("Lean.Elab.Term.registerMVarErrorCustomInfo", boxed, red_arg(x0, x1, x2, x4 borrowed, void), red_arg_boxed)]
pub fn register_mvar_error_custom_info(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    r#ref: Syntax,
    msg_data: MessageData,
) -> TermResult<()> {
    let kind = MVarErrorKind::custom(msg_data);
    register_mvar_error_info(m, MVarErrorInfo::mk(mvar_id, r#ref, kind))
}

/// `registerCustomErrorIfMVar e ref msgData`: when `e`'s head is a metavariable.
#[lean_obj::lean_export("Lean.Elab.Term.registerCustomErrorIfMVar", boxed, red_arg(x0 borrowed, x1, x2, x4 borrowed, void), red_arg_boxed)]
pub fn register_custom_error_if_mvar(
    m: &mut TermM<'_>,
    e: &Expr,
    r#ref: Syntax,
    msg_data: MessageData,
) -> TermResult<()> {
    match crate::data::vocab::expr::get_app_fn(e).view() {
        ExprView::Mvar { mvar_id } => {
            register_mvar_error_custom_info(m, mvar_id.clone(), r#ref, msg_data)
        }
        _ => Ok(()),
    }
}

/// `registerLevelMVarErrorInfo levelMVarErrorInfo`: pushed on the level error infos.
#[lean_obj::lean_export("Lean.Elab.Term.registerLevelMVarErrorInfo", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn register_level_mvar_error_info(
    m: &mut TermM<'_>,
    info: LevelMVarErrorInfo,
) -> TermResult<()> {
    m.state().update(|s| {
        let infos = List::cons(info, s.level_m_var_error_infos().clone());
        s.with_level_m_var_error_infos(infos)
    });
    Ok(())
}

/// `registerLevelMVarErrorExprInfo expr ref msgData?`: with the current local context.
#[lean_obj::lean_export("Lean.Elab.Term.registerLevelMVarErrorExprInfo", boxed, red_arg(x0, x1, x2, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn register_level_mvar_error_expr_info(
    m: &mut TermM<'_>,
    expr: Expr,
    r#ref: Syntax,
    msg_data_q: LOption<MessageData>,
) -> TermResult<()> {
    let lctx = m.inner().ctx().lctx().clone();
    register_level_mvar_error_info(m, LevelMVarErrorInfo::mk(lctx, expr, r#ref, msg_data_q))
}

static EXPLICIT_BINDER: LeanLazy<Name> = LeanLazy::new(|| {
    ["Lean", "Parser", "Term", "explicitBinder"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
});

/// `mkExplicitBinder ident type`: the syntax `(ident : type)`.
#[lean_obj::lean_export("Lean.Elab.Term.mkExplicitBinder")]
pub fn mk_explicit_binder(ident: TSyntax, r#type: TSyntax) -> Syntax {
    let args = vec![
        slean_init::core_data::init::prelude::mk_atom(LString::new("(")),
        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
            ident.raw().clone(),
        ])),
        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
            slean_init::core_data::init::prelude::mk_atom(LString::new(":")),
            r#type.raw().clone(),
        ])),
        slean_init::core_data::init::prelude::mk_null_node(LArray::new()),
        slean_init::core_data::init::prelude::mk_atom(LString::new(")")),
    ];
    slean_init::core_data::init::prelude::mk_node(
        EXPLICIT_BINDER.get().clone(),
        LArray::from_vec(args),
    )
    .raw()
    .clone()
}

/// Runs the action `x` (a Lean `TermElabM` closure) in `m`.
fn run(m: &mut impl lean_obj::monad::MonadHandle, x: &Obj) -> TermResult<Obj> {
    Closure::cast_ref(x)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// Runs `x` with the term context updated by `f` (`withReader f x`).
fn with_reader(
    m: &mut TermM<'_>,
    f: impl FnOnce(TermContext) -> TermContext,
    x: &Obj,
) -> TermResult<Obj> {
    let ctx = f(m.ctx().clone());
    m.with_ctx(&ctx, |m| run(m, x))
}

/// `withoutSavingRecAppSyntax x`: `x` without storing syntax for recursive applications.
#[lean_obj::lean_export("Lean.Elab.Term.withoutSavingRecAppSyntax", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_saving_rec_app_syntax(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    with_reader(m, |c| c.with_save_rec_app_syntax(false), &x)
}

/// `withoutPostponing x`: `x` with `tryPostpone` a no-op.
#[lean_obj::lean_export("Lean.Elab.Term.withoutPostponing", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_postponing(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    with_reader(m, |c| c.with_may_postpone(false), &x)
}

/// `withLevelNames levelNames x`: `x` with `levelNames` as the universe level names, the
/// previous ones restored after (also when `x` throws).
#[lean_obj::lean_export("Lean.Elab.Term.withLevelNames", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_level_names(m: &mut TermM<'_>, level_names: List<Name>, x: Obj) -> TermResult<Obj> {
    with_level_names_r(m, level_names, |m| run(m, &x))
}

/// `withLevelNames levelNames x` for a Rust action `x`.
pub(crate) fn with_level_names_r<T>(
    m: &mut TermM<'_>,
    level_names: List<Name>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    let saved = m.with_state(|s| s.level_names().clone());
    set_level_names(m, level_names)?;
    let r = x(m);
    set_level_names(m, saved)?;
    r
}

fn simple_name(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

static SAVE_INFO: LeanLazy<Name> = LeanLazy::new(|| simple_name("save_info"));
static NO_IMPLICIT_LAMBDA: LeanLazy<Name> = LeanLazy::new(|| simple_name("noImplicitLambda"));

/// `mkSaveInfoAnnotation e`: a metavariable annotated `save_info` (anything else unchanged).
#[lean_obj::lean_export("Lean.Elab.Term.mkSaveInfoAnnotation")]
pub fn mk_save_info_annotation(e: Expr) -> Expr {
    if matches!(e.view(), ExprView::Mvar { .. }) {
        crate::data::vocab::expr3::mk_annotation(SAVE_INFO.get().clone(), e)
    } else {
        e
    }
}

/// `isSaveInfoAnnotation? e`: the annotated expression of a `save_info` annotation.
#[lean_obj::lean_export("Lean.Elab.Term.isSaveInfoAnnotation?", boxed)]
pub fn is_save_info_annotation_q(e: &Expr) -> LOption<Expr> {
    crate::data::vocab::expr3::annotation_q(SAVE_INFO.get(), e)
}

/// `removeSaveInfoAnnotation e`: `e` without its `save_info` annotations.
#[lean_obj::lean_export("Lean.Elab.Term.removeSaveInfoAnnotation")]
pub fn remove_save_info_annotation(e: Expr) -> Expr {
    let mut e = e;
    while let Some(inner) = is_save_info_annotation_q(&e).get().cloned() {
        e = inner;
    }
    e
}

/// `hasNoImplicitLambdaAnnotation type`.
#[lean_obj::lean_export("Lean.Elab.Term.hasNoImplicitLambdaAnnotation", boxed)]
pub fn has_no_implicit_lambda_annotation(r#type: &Expr) -> bool {
    crate::data::vocab::expr3::annotation_q(NO_IMPLICIT_LAMBDA.get(), r#type)
        .get()
        .is_some()
}

/// `mkNoImplicitLambdaAnnotation type`: `type` annotated `noImplicitLambda`, once.
#[lean_obj::lean_export("Lean.Elab.Term.mkNoImplicitLambdaAnnotation")]
pub fn mk_no_implicit_lambda_annotation(r#type: Expr) -> Expr {
    if has_no_implicit_lambda_annotation(&r#type) {
        r#type
    } else {
        crate::data::vocab::expr3::mk_annotation(NO_IMPLICIT_LAMBDA.get().clone(), r#type)
    }
}

/// `withoutCheckDeprecated x`: `x` with Core's `checkDeprecated := .none`
/// (Lean/Elab/Term/TermElabM.lean).
pub fn without_check_deprecated<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> T) -> T {
    {
        use lean_types::lean::core_m::ContextApi as _;
        crate::elab::port_util::with_core_ctx_t(
            m,
            |ctx| ctx.with_check_deprecated(lean_types::lean::core_m::DeprecationCheck::None),
            x,
        )
    }
}

/// `saveContext`: the parts of the context `withSavedContext` restores.
#[lean_obj::lean_export("Lean.Elab.Term.saveContext", boxed, red_arg(x0 borrowed, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn save_context(m: &mut TermM<'_>) -> TermResult<SavedContext> {
    let ctx = m.ctx().clone();
    let cold = m.inner().inner().ctx().to_cold().clone();
    // `getOptions`: the options, checked against reads inside a recording computation.
    let options = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let level_names = m.with_state(|s| s.level_names().clone());
    // v4.37 also saves Core's `checkDeprecated` (Lean/Elab/Term/TermElabM.lean's `saveContext`).
    Ok({
        use lean_types::lean::core_m::ContextApi as _;
        SavedContext::mk(
            ctx.decl_name_q().clone(),
            options,
            cold.open_decls().clone(),
            ctx.macro_stack().clone(),
            ctx.err_to_sorry(),
            level_names,
            ctx.fixed_term_elabs().clone(),
            m.inner().inner().ctx().check_deprecated(),
        )
    })
}

/// `tryPostpone`: throws `Exception.postpone` when the context allows postponing.
#[lean_obj::lean_export("Lean.Elab.Term.tryPostpone", boxed)]
pub fn try_postpone(m: &mut TermM<'_>) -> TermResult<()> {
    if m.ctx().may_postpone() {
        return Err(crate::elab::exception::postpone_exception());
    }
    Ok(())
}

/// `isMVarApp e`: whether `e` reduces (unfolding `[reducible]` only) to `?m ...`.
#[lean_obj::lean_export("Lean.Elab.Term.isMVarApp", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn is_mvar_app(m: &mut TermM<'_>, e: Expr) -> TermResult<bool> {
    let e = crate::meta::meta_basic::exports::whnf_r(m.inner_mut(), e)?;
    Ok(matches!(
        crate::data::vocab::expr::get_app_fn(&e).view(),
        ExprView::Mvar { .. }
    ))
}

/// `tryPostponeIfMVar e`: postpones (when allowed) if `e`'s head is a metavariable.
#[lean_obj::lean_export("Lean.Elab.Term.tryPostponeIfMVar", boxed)]
pub fn try_postpone_if_mvar(m: &mut TermM<'_>, e: Expr) -> TermResult<()> {
    if is_mvar_app(m, e)? {
        try_postpone(m)?;
    }
    Ok(())
}

/// `tryPostponeIfNoneOrMVar e?`.
#[lean_obj::lean_export("Lean.Elab.Term.tryPostponeIfNoneOrMVar", boxed)]
pub fn try_postpone_if_none_or_mvar(m: &mut TermM<'_>, e_q: LOption<Expr>) -> TermResult<()> {
    match e_q.get() {
        Some(e) => try_postpone_if_mvar(m, e.clone()),
        None => try_postpone(m),
    }
}

/// `mkPartialTermInfo elaborator stx expectedType? lctx?`: the info of a term whose elaboration
/// failed, in `lctx?` or the current local context.
#[lean_obj::lean_export("Lean.Elab.Term.mkPartialTermInfo", boxed, red_arg(x0, x1, x2, x3, x6 borrowed, void), red_arg_boxed)]
pub fn mk_partial_term_info(
    m: &mut TermM<'_>,
    elaborator: Name,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    lctx_q: LOption<lean_types::lean::local_context::LocalContext>,
) -> TermResult<lean_types::lean::elab::info_tree::types::Info> {
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi, Info, InfoApi, PartialTermInfo, PartialTermInfoApi,
    };
    let lctx = match lctx_q.get() {
        Some(l) => l.clone(),
        None => m.inner().ctx().lctx().clone(),
    };
    let info = PartialTermInfo::mk(ElabInfo::mk(elaborator, stx), lctx, expected_type_q);
    Ok(Info::of_partial_term_info(info))
}

/// `Std.TreeMap.get?` on the tree (`Std.DTreeMap.Internal.Impl`: `inner size k v l r` or
/// `leaf`) ordered by `cmp`.
pub(crate) fn tree_get<'a>(
    t: &'a Obj,
    k: &Obj,
    cmp: impl Fn(&Obj, &Obj) -> std::cmp::Ordering,
) -> Option<&'a Obj> {
    let mut t = t;
    loop {
        let c = t.ctor().filter(|c| c.tag() == 0)?;
        match cmp(k, c.field(1)) {
            std::cmp::Ordering::Less => t = c.field(3),
            std::cmp::Ordering::Greater => t = c.field(4),
            std::cmp::Ordering::Equal => return Some(c.field(2)),
        }
    }
}

/// The order of `MVarIdMap` (`Name.quickCmp` on the metavariables' names).
fn mvar_id_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
}

/// `(← read).sectionFVars.find? n`: the section variable named `n`.
pub(crate) fn section_fvar(m: &TermM<'_>, n: &Name) -> Option<Expr> {
    tree_get(m.ctx().section_f_vars(), n.as_obj(), mvar_id_cmp).map(|e| Expr::cast_ref(e).clone())
}

/// `getSyntheticMVarDecl? mvarId`.
#[lean_obj::lean_export("Lean.Elab.Term.getSyntheticMVarDecl?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn get_synthetic_mvar_decl_q(
    m: &mut TermM<'_>,
    mvar_id: &MVarId,
) -> TermResult<LOption<SyntheticMVarDecl>> {
    Ok(m.with_state(|s| {
        let d = tree_get(s.synthetic_m_vars(), mvar_id.as_obj(), mvar_id_cmp);
        LOption::from_option(d.map(|d| SyntheticMVarDecl::cast_ref(d).clone()))
    }))
}

/// `isTacticOrPostponedHole? e`: the metavariable `e`, when a tactic block or a postponed
/// elaboration will fill it.
#[lean_obj::lean_export("Lean.Elab.Term.isTacticOrPostponedHole?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn is_tactic_or_postponed_hole_q(m: &mut TermM<'_>, e: &Expr) -> TermResult<LOption<MVarId>> {
    let ExprView::Mvar { mvar_id } = e.view() else {
        return Ok(LOption::none());
    };
    let decl = get_synthetic_mvar_decl_q(m, mvar_id)?;
    let hole = decl.get().is_some_and(|d| {
        matches!(
            d.kind().view(),
            SyntheticMVarKindView::Tactic { .. } | SyntheticMVarKindView::Postponed { .. }
        )
    });
    Ok(if hole {
        LOption::some(mvar_id.clone())
    } else {
        LOption::none()
    })
}

/// `mkTermInfo elaborator stx e expectedType? lctx? isBinder isDisplayableTerm`: the term's info,
/// or the hole a later elaboration fills (unless a nested elaboration already emitted it).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.mkTermInfo", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x8 borrowed, x9 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn mk_term_info(
    m: &mut TermM<'_>,
    elaborator: Name,
    stx: Syntax,
    e: Expr,
    expected_type_q: LOption<Expr>,
    lctx_q: LOption<lean_types::lean::local_context::LocalContext>,
    is_binder: bool,
    is_displayable_term: bool,
) -> TermResult<lean_types::init::core::Sum<lean_types::lean::elab::info_tree::types::Info, MVarId>>
{
    use lean_types::init::core::SumApi;
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi, Info, InfoApi, TermInfo, TermInfoApi,
    };
    if let Some(mvar_id) = is_tactic_or_postponed_hole_q(m, &e)?.get() {
        if !has_info_hole_for(m, mvar_id)? {
            return Ok(lean_types::init::core::Sum::inr(mvar_id.clone()));
        }
    }
    let e = remove_save_info_annotation(e);
    let lctx = match lctx_q.get() {
        Some(l) => l.clone(),
        None => m.inner().ctx().lctx().clone(),
    };
    let info = TermInfo::mk(
        ElabInfo::mk(elaborator, stx),
        lctx,
        expected_type_q,
        e,
        is_binder,
        is_displayable_term,
    );
    Ok(lean_types::init::core::Sum::inl(Info::of_term_info(info)))
}

/// `ensureType e`: `e` when it is a type, or unifies with a sort, or coerces to one; otherwise
/// Lean's "type expected" error (abort when `e` already holds a synthetic sorry).
#[lean_obj::lean_export("Lean.Elab.Term.ensureType", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn ensure_type(m: &mut TermM<'_>, e: Expr) -> TermResult<Expr> {
    if crate::meta::infer_type::exports::is_type(m.inner_mut(), e.clone())? {
        return Ok(e);
    }
    let e_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
    let u = crate::meta::meta_basic::exports::mk_fresh_level_mvar(m.inner_mut())?;
    let sort = crate::data::vocab::expr::mk_sort(u);
    if crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), e_type.clone(), sort)? {
        return Ok(e);
    }
    if let Some(coerced) = crate::meta::coe::exports::coerce_to_sort_q(m.inner_mut(), e.clone())?
        .get()
        .cloned()
    {
        return Ok(coerced);
    }
    let e2 = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
        m,
        e.clone(),
    )?);
    if crate::data::util::sorry::has_synthetic_sorry(&e2) {
        return Err(crate::elab::exception::abort_term_exception());
    }
    let e3 = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
        m, e,
    )?);
    let t3 = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
        m, e_type,
    )?);
    let msg = MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "type expected, got\n  (",
                    )),
                    crate::data::vocab::message_format::of_expr_port(e3),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    " : ",
                )),
            ),
            crate::data::vocab::message_format::of_expr_port(t3),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(")")),
    );
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// `elabType stx`: `stx` elaborated as a type.
#[lean_obj::lean_export("Lean.Elab.Term.elabType", boxed)]
pub fn elab_type(m: &mut TermM<'_>, stx: Syntax) -> TermResult<Expr> {
    let u = crate::meta::meta_basic::exports::mk_fresh_level_mvar(m.inner_mut())?;
    let sort = crate::data::vocab::expr::mk_sort(u);
    let ty =
        crate::elab::term::term_elab_m::elab_term(m, stx.clone(), LOption::some(sort), true, true)?;
    with_ref(m, &stx, |m| ensure_type(m, ty))
}

/// `withRef ref x` in `TermElabM`: `x` with the core context's reference at `ref` (when it has
/// a position).
pub(crate) fn with_ref<R>(m: &mut TermM<'_>, r: &Syntax, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
    let core_ctx = m.inner().inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(
        |meta| meta.map_inner(|core| core.rebind(&core_ctx)),
        |m| f(m),
    )
}

/// `tryPostponeIfHasMVars? expectedType?`: the instantiated expected type, or `none` (after
/// postponing when allowed) when it is missing or still has metavariables.
#[lean_obj::lean_export("Lean.Elab.Term.tryPostponeIfHasMVars?", boxed)]
pub fn try_postpone_if_has_mvars_q(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
) -> TermResult<LOption<Expr>> {
    use lean_types::expr_data::ExprDataApi as _;
    try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return Ok(LOption::none());
    };
    let expected_type = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, expected_type)?;
    if expected_type.has_expr_mvar() {
        try_postpone(m)?;
        return Ok(LOption::none());
    }
    Ok(LOption::some(expected_type))
}

/// `withExpectedType expectedType? x`: `x` applied to the expected type, which must be known
/// (postponing first when it is missing or a metavariable application).
#[lean_obj::lean_export("Lean.Elab.Term.withExpectedType", boxed)]
pub fn with_expected_type(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
    x: Obj,
) -> TermResult<Expr> {
    try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let Some(expected_type) = expected_type_q.get().cloned() else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "expected type must be known",
        ));
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    let r = Closure::cast_ref(&x)
        .call(m, vec![expected_type.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(Expr::from_obj(r))
}

/// `withTheReader Core.Context f x` in `TermElabM`: `x` with the core context `core_ctx`.
fn with_core_ctx<R>(
    m: &mut TermM<'_>,
    core_ctx: &lean_types::lean::core_m::Context,
    f: impl FnOnce(&mut TermM<'_>) -> R,
) -> R {
    m.with_inner(
        |meta| meta.map_inner(|core| core.rebind(core_ctx)),
        |m| f(m),
    )
}

/// `withSavedContext savedCtx x`: `x` in the context `saveContext` saved (its declaration name,
/// macro stack, error recovery, fixed elaborators, options, open declarations and level names).
#[lean_obj::lean_export("Lean.Elab.Term.withSavedContext", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_saved_context(m: &mut TermM<'_>, saved_ctx: SavedContext, x: Obj) -> TermResult<Obj> {
    with_saved_context_r(m, &saved_ctx, |m| run(m, &x))
}

/// `withSavedContext savedCtx x` for a Rust action `x`.
pub(crate) fn with_saved_context_r<T>(
    m: &mut TermM<'_>,
    saved_ctx: &SavedContext,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let term_ctx = m
        .ctx()
        .clone()
        .with_decl_name_q(saved_ctx.decl_name_q().clone())
        .with_macro_stack(saved_ctx.macro_stack().clone())
        .with_err_to_sorry(saved_ctx.err_to_sorry())
        .with_fixed_term_elabs(saved_ctx.fixed_term_elabs().clone());
    // `ctx.setOptions savedCtx.options` with `openDecls := savedCtx.openDecls`.
    let core = m.inner().inner().ctx().clone();
    let options = saved_ctx.options().clone();
    let flags = crate::env::core_m::option_flags_of_options(&options);
    let cold = core
        .to_cold()
        .clone()
        .with_options(options)
        .with_open_decls(saved_ctx.open_decls().clone());
    let core =
        lean_types::lean::core_m::ContextApi::with_option_flags(core.with_to_cold(cold), flags);
    // v4.37 also restores Core's `checkDeprecated` (Lean/Elab/Term/TermElabM.lean's `withSavedContext`).
    let core = core.with_check_deprecated(saved_ctx.check_deprecated());
    let level_names = saved_ctx.level_names().clone();
    m.with_ctx(&term_ctx, |m| {
        with_core_ctx(m, &core, |m| with_level_names_r(m, level_names, x))
    })
}

/// `withPushMacroExpansionStack beforeStx afterStx x` in `TermElabM`: `x` with that expansion on
/// the macro stack.
pub fn with_push_macro_expansion_stack(
    m: &mut TermM<'_>,
    before_stx: Syntax,
    after_stx: Syntax,
    x: Obj,
) -> TermResult<Obj> {
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
    let elem = MacroStackElem::mk(before_stx, after_stx);
    with_reader(
        m,
        |c| {
            let stack = List::cons(elem, c.macro_stack().clone());
            c.with_macro_stack(stack)
        },
        &x,
    )
}

/// `withPushMacroExpansionStack beforeStx afterStx x` (v4.37: in any `MonadWithReaderOf Context
/// m`): `withTheReader Context` pushing `{ before := beforeStx, after := afterStx }` on the
/// context's macro stack, around `x`.
#[lean_obj::lean_export("Lean.Elab.Term.withPushMacroExpansionStack", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn with_push_macro_expansion_stack_entry(
    inst: lean_types::init::prelude::MonadWithReaderOf<Obj>,
    before_stx: Syntax,
    after_stx: Syntax,
    x: Obj,
) -> Obj {
    use lean_types::init::prelude::MonadWithReaderOfApi as _;
    let push = lean_obj::closure::Closure::from_fn_with(
        [before_stx.into_obj(), after_stx.into_obj()],
        1,
        |caps, args| {
            use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
            let elem = MacroStackElem::mk(
                Syntax::from_obj(caps[0].clone()),
                Syntax::from_obj(caps[1].clone()),
            );
            let ctx = TermContext::from_obj(args.into_iter().next().expect("the context"));
            let stack = List::cons(elem, ctx.macro_stack().clone());
            ctx.with_macro_stack(stack).into_obj()
        },
    );
    Closure::cast_ref(inst.with_reader()).apply(vec![Obj::boxed(0), push.into_obj(), x])
}

/// `throwErrorIfErrors`: Lean's "Error(s)" when errors were logged (for testing).
#[lean_obj::lean_export("Lean.Elab.Term.throwErrorIfErrors", boxed)]
pub fn throw_error_if_errors(m: &mut TermM<'_>) -> TermResult<()> {
    let errors = m
        .inner()
        .inner()
        .with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
    if errors {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "Error(s)",
        ));
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    Ok(())
}

/// `levelMVarToParam e except`: unassigned universe metavariables (but those `except` names)
/// become fresh parameters `u_i`, recorded first in the level names.
#[lean_obj::lean_export("Lean.Elab.Term.levelMVarToParam", boxed, red_arg(x0, x1, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn level_mvar_to_param(m: &mut TermM<'_>, e: Expr, except: Obj) -> TermResult<Expr> {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::UnivMVarParamResultApi;
    let level_names = m.with_state(|s| s.level_names().clone());
    let already_used =
        Closure::from_fn_with(vec![level_names.clone().into_obj()], 1, |caps, args| {
            let names = List::<Name>::cast_ref(&caps[0]);
            let n = Name::cast_ref(&args[0]);
            let used = names.iter().any(|x| {
                <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(x.as_obj(), n.as_obj())
            });
            Obj::boxed(used as usize)
        });
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    let r = crate::data::vocab::level_mvar_to_param::level_mvar_to_param(
        mctx,
        already_used.into_obj(),
        except,
        e,
        simple_name("u"),
        lean_obj::Nat::from_u64(1),
    );
    let mut names: Vec<Name> = r.new_param_names().iter().cloned().collect();
    names.reverse();
    names.extend(level_names.iter().cloned());
    set_level_names(m, List::from_vec(names))?;
    let new_mctx = r.mctx().clone();
    m.inner_mut().state().update(|s| s.with_mctx(new_mctx));
    Ok(r.expr().clone())
}

/// Runs a `LevelElabM` action from `TermElabM` (`liftLevelM`): `run` gets the level context (the
/// options, reference and whether auto-bound implicits are on) and state (name generator,
/// metavariable context, level names); its final state is stored back.
fn lift_level_m<A: lean_obj::Value>(
    m: &mut TermM<'_>,
    run: impl FnOnce(
        lean_types::lean::elab::level::Context,
        lean_types::lean::elab::level::State,
    ) -> lean_types::init::prelude::Result<
        Exception,
        lean_types::lean::elab::level::State,
        A,
    >,
) -> TermResult<A> {
    use lean_types::init::prelude::ResultView;
    use lean_types::lean::core_m::{ContextApi as _, StateApi as CoreStateApi};
    use lean_types::lean::elab::auto_bound::AutoBoundImplicitContextApi as _;
    use lean_types::lean::elab::level::{Context, ContextApi as _, State, StateApi as _};
    use lean_types::lean::meta::basic::StateApi as _;
    let auto_bound = m
        .ctx()
        .auto_bound_implicit_context()
        .get()
        .is_some_and(|c| c.auto_implicit_enabled());
    let core_ctx = m.inner().inner().ctx().clone();
    let lvl_ctx = Context::mk(
        crate::env::core_m_ops::checked_options(&core_ctx),
        core_ctx.r#ref().clone(),
        auto_bound,
    );
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    let ngen = m.inner().inner().with_state(|s| s.ngen().clone());
    let level_names = m.with_state(|s| s.level_names().clone());
    let r = run(lvl_ctx, State::mk(ngen, mctx, level_names));
    match r.view() {
        ResultView::Ok { a0, a1 } => {
            let (mctx, ngen, names) = (
                a1.mctx().clone(),
                a1.ngen().clone(),
                a1.level_names().clone(),
            );
            m.inner_mut().state().update(|s| s.with_mctx(mctx));
            m.inner_mut()
                .inner_mut()
                .state()
                .update(|s| CoreStateApi::with_ngen(s, ngen));
            set_level_names(m, names)?;
            Ok(a0.clone())
        }
        ResultView::Error { a0, .. } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

/// `liftLevelM x`: the `LevelElabM` action `x` run from `TermElabM`.
#[lean_obj::lean_export("Lean.Elab.Term.liftLevelM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn lift_level_m_entry(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    lift_level_m(m, |c, s| {
        lean_types::init::prelude::Result::from_obj(
            Closure::cast_ref(&x).apply(vec![c.into_obj(), s.into_obj()]),
        )
    })
}

/// `elabLevel stx`: the universe level `stx` denotes.
#[lean_obj::lean_export("Lean.Elab.Term.elabLevel", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn elab_level(m: &mut TermM<'_>, stx: Syntax) -> TermResult<lean_types::lean::level::Level> {
    lift_level_m(m, |c, s| crate::elab::level::elab_level(stx, c, s))
}

/// `registerSyntheticMVar stx mvarId kind`: a pending synthetic metavariable.
#[lean_obj::lean_export("Lean.Elab.Term.registerSyntheticMVar", boxed, red_arg(x0, x1, x2, x4 borrowed, void), red_arg_boxed)]
pub fn register_synthetic_mvar(
    m: &mut TermM<'_>,
    stx: Syntax,
    mvar_id: MVarId,
    kind: lean_types::lean::elab::term::term_elab_m::SyntheticMVarKind,
) -> TermResult<()> {
    let decl = SyntheticMVarDecl::mk(stx, kind);
    m.state().update(|s| {
        let map = crate::data::vocab::expr_odb::spec_entries::dtree_insert_mvar_id(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(mvar_id.clone())),
            decl.into_obj(),
            s.synthetic_m_vars().clone(),
        );
        let pending = List::cons(mvar_id, s.pending_m_vars().clone());
        s.with_synthetic_m_vars(map).with_pending_m_vars(pending)
    });
    Ok(())
}

/// `registerSyntheticMVarWithCurrRef mvarId kind`: at the current reference.
#[lean_obj::lean_export("Lean.Elab.Term.registerSyntheticMVarWithCurrRef", boxed, red_arg(x0, x1, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn register_synthetic_mvar_with_curr_ref(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    kind: lean_types::lean::elab::term::term_elab_m::SyntheticMVarKind,
) -> TermResult<()> {
    use lean_types::lean::core_m::ContextApi as _;
    let r = m.inner().inner().ctx().r#ref().clone();
    register_synthetic_mvar(m, r, mvar_id, kind)
}

/// `registerMVarArgName mvarId argName`.
#[lean_obj::lean_export("Lean.Elab.Term.registerMVarArgName", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn register_mvar_arg_name(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    arg_name: Name,
) -> TermResult<()> {
    m.state().update(|s| {
        let map = crate::data::vocab::expr_odb::spec_entries::dtree_insert_mvar_id(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(mvar_id)),
            arg_name.into_obj(),
            s.mvar_arg_names().clone(),
        );
        s.with_mvar_arg_names(map)
    });
    Ok(())
}

/// `withReader` on the `Meta.Context` from `TermElabM`: `x` with the meta context `meta_ctx`.
pub(crate) fn with_meta_ctx<T>(
    m: &mut TermM<'_>,
    meta_ctx: &lean_types::lean::meta::basic::Context,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    m.with_inner(|meta| meta.rebind(meta_ctx), |m| x(m))
}

/// `mvarId.withContext x`: `x` in the metavariable's local context and local instances.
pub(crate) fn with_mvar_context<T>(
    m: &mut TermM<'_>,
    mvar_id: &MVarId,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(m.inner_mut(), mvar_id.clone())?;
    let meta_ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), decl.lctx().clone()),
        decl.local_instances().clone(),
    );
    with_meta_ctx(m, &meta_ctx, x)
}

/// `try x catch ex => h ex` in `TermElabM` (`Core.tryCatch`): interrupts and runtime exceptions
/// are not caught.
pub(crate) fn try_catch<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
    h: impl FnOnce(&mut TermM<'_>, Exception) -> TermResult<T>,
) -> TermResult<T> {
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                h(m, ex)
            }
        }
    }
}

/// `commitWhen x` in `TermElabM`: the state `x` leaves when it returns `true`, the saved one
/// otherwise (and when it throws a caught exception).
pub(crate) fn commit_when(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<bool>,
) -> TermResult<bool> {
    let s = crate::elab::term::term_elab_m::save_state(m)?;
    let s2 = s.clone();
    try_catch(
        m,
        |m| {
            let b = x(m)?;
            if !b {
                crate::elab::term::term_elab_m::saved_state_restore(m, s, false)?;
            }
            Ok(b)
        },
        |m, ex| {
            crate::elab::term::term_elab_m::saved_state_restore(m, s2, false)?;
            Err(ex)
        },
    )
}

/// `mkSyntheticSorryFor expectedType?`: a synthetic `sorry` of the expected type (a fresh type
/// metavariable when there is none).
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.mkSyntheticSorryFor", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn mk_synthetic_sorry_for(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let expected_type = match expected_type_q.get().cloned() {
        Some(t) => t,
        None => crate::meta::meta_basic::exports::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            Name::anonymous(),
        )?,
    };
    crate::meta::sorry::exports::mk_labeled_sorry(m.inner_mut(), expected_type, true, false)
}

/// `exceptionToSorry ex expectedType?`: `ex` logged, and a synthetic `sorry` in place of the
/// failed elaboration.
#[lean_obj::lean_export("Lean.Elab.Term.exceptionToSorry", boxed)]
pub fn exception_to_sorry(
    m: &mut TermM<'_>,
    ex: Exception,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    crate::core::rt::log::log_exception(m, &ex)?;
    mk_synthetic_sorry_for(m, expected_type_q)
}

/// `withIncRecDepth x` in `TermElabM`: Lean's maximum recursion error at the limit, else `x` one
/// level deeper.
pub(crate) fn with_inc_rec_depth<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as CoreContextApi};
    let core = m.inner().inner().ctx().clone();
    let curr = core.curr_rec_depth().clone();
    // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
    if !core.to_cold().max_rec_depth().is_zero() && &curr == core.to_cold().max_rec_depth() {
        let r = core.r#ref().clone();
        return Err(crate::core::rt::core_m::max_rec_depth_error(r));
    }
    let next = curr.add(&lean_obj::Nat::from_u64(1));
    let core = CoreContextApi::with_curr_rec_depth(core, next);
    with_core_ctx(m, &core, x)
}

/// `withoutAutoBoundImplicit k`: `k` with auto-bound implicits off.
#[lean_obj::lean_export("Lean.Elab.Term.withoutAutoBoundImplicit", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_auto_bound_implicit(m: &mut TermM<'_>, k: Obj) -> TermResult<Obj> {
    with_reader(
        m,
        |c| c.with_auto_bound_implicit_context(LOption::none()),
        &k,
    )
}

/// `withAutoBoundImplicitForbiddenPred p x`: `x` with names satisfying `p` also forbidden as
/// auto-bound implicits.
#[lean_obj::lean_export("Lean.Elab.Term.withAutoBoundImplicitForbiddenPred", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_auto_bound_implicit_forbidden_pred(
    m: &mut TermM<'_>,
    p: Obj,
    x: Obj,
) -> TermResult<Obj> {
    with_reader(
        m,
        |c| {
            let old = c.auto_bound_implicit_forbidden().clone();
            let pred = Closure::from_fn_with(vec![p.clone(), old], 1, |caps, args| {
                let n = args[0].clone();
                let yes = |f: &Obj, n: Obj| Closure::cast_ref(f).apply1(n).unbox() == Some(1);
                Obj::boxed((yes(&caps[0], n.clone()) || yes(&caps[1], n)) as usize)
            });
            c.with_auto_bound_implicit_forbidden(pred.into_obj())
        },
        &x,
    )
}

/// `LVal.getRef`: the syntax of a field access.
#[lean_obj::lean_export("Lean.Elab.Term.LVal.getRef", boxed)]
pub fn lval_get_ref(lval: &lean_types::lean::elab::term::term_elab_m::LVal) -> Syntax {
    use lean_types::lean::elab::term::term_elab_m::LValView;
    match lval.view() {
        LValView::FieldIdx { r#ref, .. } | LValView::FieldName { r#ref, .. } => r#ref.clone(),
        _ => unreachable!(),
    }
}

/// `LVal.isFieldName`.
#[lean_obj::lean_export("Lean.Elab.Term.LVal.isFieldName", boxed)]
pub fn lval_is_field_name(lval: &lean_types::lean::elab::term::term_elab_m::LVal) -> bool {
    use lean_types::lean::elab::term::term_elab_m::LValView;
    matches!(lval.view(), LValView::FieldName { .. })
}

/// `Context.autoBoundImplicit`: whether auto-bound implicits are on.
#[lean_obj::lean_export("Lean.Elab.Term.Context.autoBoundImplicit", boxed)]
pub fn context_auto_bound_implicit(ctx: &TermContext) -> bool {
    use lean_types::lean::elab::auto_bound::AutoBoundImplicitContextApi as _;
    ctx.auto_bound_implicit_context()
        .get()
        .is_some_and(|c| c.auto_implicit_enabled())
}

/// `extraMsgToMsg extraErrorMsg?`: the extra message on its own line, or nothing.
#[lean_obj::lean_export("Lean.Elab.Term.extraMsgToMsg", boxed)]
pub fn extra_msg_to_msg(extra_error_msg_q: &LOption<MessageData>) -> MessageData {
    match extra_error_msg_q.get() {
        Some(msg) => MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new("\n")),
            msg.clone(),
        ),
        None => crate::lean_globals::lean::message::NIL.get().clone(),
    }
}

/// `observing x`: `x`'s value or error with the state it reached, the state itself rolled back
/// (info trees included); a postponement rolls back and rethrows.
#[lean_obj::lean_export("Lean.Elab.Term.observing", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn observing(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    Ok(observing_r(m, |m| run(m, &x))?.into_obj())
}

pub(crate) fn observing_r<T: Value>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<
    lean_types::init::prelude::Result<
        Exception,
        lean_types::lean::elab::term::term_elab_m::TermSavedState,
        T,
    >,
> {
    use lean_types::init::prelude::{Result as EResult, ResultApi};
    use lean_types::lean::exception::ExceptionView;
    let s = crate::elab::term::term_elab_m::save_state(m)?;
    match x(m) {
        Ok(e) => {
            let s_new = crate::elab::term::term_elab_m::save_state(m)?;
            crate::elab::term::term_elab_m::saved_state_restore(m, s, true)?;
            Ok(EResult::ok(e, s_new))
        }
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            match ex.view() {
                ExceptionView::Error { .. } => {
                    let s_new = crate::elab::term::term_elab_m::save_state(m)?;
                    crate::elab::term::term_elab_m::saved_state_restore(m, s, true)?;
                    Ok(EResult::error(ex, s_new))
                }
                _ => {
                    if crate::elab::exception::is_postpone_exception(&ex) {
                        crate::elab::term::term_elab_m::saved_state_restore(m, s, true)?;
                    }
                    Err(ex)
                }
            }
        }
    }
}

/// `applyResult result`: the state `observing` captured, then its value or error.
#[lean_obj::lean_export("Lean.Elab.Term.applyResult", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn apply_result(m: &mut TermM<'_>, result: Obj) -> TermResult<Obj> {
    apply_result_r(m, lean_types::init::prelude::Result::from_obj(result))
}

pub(crate) fn apply_result_r<T: Value>(
    m: &mut TermM<'_>,
    result: lean_types::init::prelude::Result<
        Exception,
        lean_types::lean::elab::term::term_elab_m::TermSavedState,
        T,
    >,
) -> TermResult<T> {
    use lean_types::init::prelude::ResultView;
    match result.view() {
        ResultView::Ok { a0, a1 } => {
            crate::elab::term::term_elab_m::saved_state_restore(m, a1.clone(), true)?;
            Ok(a0.clone())
        }
        ResultView::Error { a0, a1 } => {
            crate::elab::term::term_elab_m::saved_state_restore(m, a1.clone(), true)?;
            Err(a0.clone())
        }
        _ => unreachable!(),
    }
}

/// `commitIfDidNotPostpone x`: `x`, keeping its state changes unless it postponed.
#[lean_obj::lean_export("Lean.Elab.Term.commitIfDidNotPostpone", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn commit_if_did_not_postpone(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    let r = observing(m, x)?;
    apply_result(m, r)
}

/// `throwMVarError m`: abort when errors were already logged, else Lean's error `m`.
#[lean_obj::lean_export("Lean.Elab.Term.throwMVarError", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn throw_mvar_error(m: &mut TermM<'_>, msg: MessageData) -> TermResult<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    let errors = m
        .inner()
        .inner()
        .with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
    if errors {
        return Err(crate::elab::exception::abort_term_exception());
    }
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)
}

static DEBUG_BY_AS_SORRY: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["debug", "byAsSorry"]));

/// `mkTacticMVar type tacticCode kind delayOnMVars`: a synthetic opaque metavariable a tactic
/// block fills later (or a `sorry` for a proposition under `debug.byAsSorry`).
#[lean_obj::lean_export("Lean.Elab.Term.mkTacticMVar", boxed)]
pub fn mk_tactic_mvar(
    m: &mut TermM<'_>,
    r#type: Expr,
    tactic_code: Syntax,
    kind: lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
    delay_on_mvars: bool,
) -> TermResult<Expr> {
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarKind, SyntheticMVarKindApi};
    use lean_types::lean::metavar_context::MetavarKind;
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    if crate::elab::options::get_bool_option(&opts, DEBUG_BY_AS_SORRY.get(), false)
        && crate::meta::infer_type::exports::is_prop(m.inner_mut(), r#type.clone())?
    {
        return with_ref(m, &tactic_code, |m| {
            crate::meta::sorry::exports::mk_labeled_sorry(m.inner_mut(), r#type, false, true)
        });
    }
    let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        LOption::some(r#type),
        MetavarKind::SyntheticOpaque,
        Name::anonymous(),
    )?;
    let ExprView::Mvar { mvar_id } = mvar.view() else {
        unreachable!("mkFreshExprMVar returns a metavariable")
    };
    let mvar_id = mvar_id.clone();
    let r = m.inner().inner().ctx().r#ref().clone();
    let saved = save_context(m)?;
    let k = SyntheticMVarKind::tactic(tactic_code, saved, kind, delay_on_mvars);
    register_synthetic_mvar(m, r, mvar_id, k)?;
    Ok(mvar)
}

/// `mkInstMVar type extraErrorMsg?`: a synthetic metavariable for an instance, synthesized now or
/// registered as pending.
#[lean_obj::lean_export("Lean.Elab.Term.mkInstMVar", boxed)]
pub fn mk_inst_mvar(
    m: &mut TermM<'_>,
    r#type: Expr,
    extra_error_msg_q: LOption<MessageData>,
) -> TermResult<Expr> {
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarKind, SyntheticMVarKindApi};
    use lean_types::lean::metavar_context::MetavarKind;
    let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        LOption::some(r#type),
        MetavarKind::Synthetic,
        Name::anonymous(),
    )?;
    let ExprView::Mvar { mvar_id } = mvar.view() else {
        unreachable!("mkFreshExprMVar returns a metavariable")
    };
    let mvar_id = mvar_id.clone();
    let done = crate::elab::term::term_elab_m::synthesize_inst_mvar_core(
        m,
        mvar_id.clone(),
        LOption::none(),
        &extra_error_msg_q,
    )?;
    if !done {
        register_synthetic_mvar_with_curr_ref(
            m,
            mvar_id,
            SyntheticMVarKind::type_class(extra_error_msg_q),
        )?;
    }
    Ok(mvar)
}

/// `collectUnassignedMVars type init except`: the unassigned metavariables of `type` (and,
/// first, those their types depend on) not in `init` and not satisfying `except`, after `init`.
#[lean_obj::lean_export("Lean.Elab.Term.collectUnassignedMVars", boxed, red_arg(x0, x1, x2, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn collect_unassigned_mvars(
    m: &mut TermM<'_>,
    r#type: Expr,
    init: LArray<Expr>,
    except: Obj,
) -> TermResult<LArray<Expr>> {
    let mvar_ids = crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), r#type)?;
    if mvar_ids.is_empty() {
        return Ok(init);
    }
    let ids = lean_types::List::from_vec(mvar_ids.iter().cloned().collect());
    collect_unassigned_mvars_go(m, except, ids, init.clone(), init)
}

/// `collectUnassignedMVars.go except mvarIds result visited` (private in Lean): a work list
/// processed from the front; an unassigned metavariable whose type mentions unvisited ones is
/// revisited after them.
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.collectUnassignedMVars.go", boxed, red_arg(x0, x1, x2, x3, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn collect_unassigned_mvars_go(
    m: &mut TermM<'_>,
    except: Obj,
    mvar_ids: lean_types::List<MVarId>,
    result: LArray<Expr>,
    visited: LArray<Expr>,
) -> TermResult<LArray<Expr>> {
    use crate::elab::term::term_elab_m::mvar_id_is_assigned_typed as term_mvar_id_is_assigned;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let contains =
        |a: &LArray<Expr>, e: &Expr| a.iter().any(|x| slean_leanobj::expr_eq::expr_eqv(x, e));
    let mut work: std::collections::VecDeque<MVarId> = mvar_ids.iter().cloned().collect();
    let mut result = result;
    let mut visited = visited;
    while let Some(mvar_id) = work.pop_front() {
        let e = crate::data::vocab::expr::mk_mvar(mvar_id.clone());
        visited = visited.push(e.clone());
        if term_mvar_id_is_assigned(m, &mvar_id)? {
            continue;
        }
        let excepted = || {
            Closure::cast_ref(&except)
                .apply1(mvar_id.clone().into_obj())
                .unbox()
                == Some(1)
        };
        if contains(&result, &e) || excepted() {
            continue;
        }
        let decl = get_mvar_decl(m, mvar_id.clone())?;
        let new_ids =
            crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), decl.r#type().clone())?;
        let new_ids: Vec<MVarId> = new_ids
            .iter()
            .filter(|id| !contains(&visited, &crate::data::vocab::expr::mk_mvar((*id).clone())))
            .cloned()
            .collect();
        if new_ids.is_empty() {
            result = result.push(e);
        } else {
            // `mvarIdsNew.toList ++ mvarId :: mvarIds`.
            work.push_front(mvar_id);
            for id in new_ids.into_iter().rev() {
                work.push_front(id);
            }
        }
    }
    Ok(result)
}

/// `ensureNoUnassignedMVars decl`: the unassigned metavariables of `decl` that have error infos
/// logged as errors, and the command aborted when there were any.
#[lean_obj::lean_export("Lean.Elab.Term.ensureNoUnassignedMVars", boxed)]
pub fn ensure_no_unassigned_mvars(
    m: &mut TermM<'_>,
    decl: lean_types::lean::declaration::Declaration,
) -> TermResult<()> {
    let pending = crate::meta::collect_mvars::exports::get_mvars_at_decl(m.inner_mut(), decl)?;
    if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        &pending,
        LOption::none(),
    )? {
        return Err(crate::elab::exception::abort_command_exception());
    }
    Ok(())
}

/// `mkTermInfo`'s `Sum Info MVarId` as `withInfoContext'` takes it.
fn info_or_hole(
    r: lean_types::init::core::Sum<lean_types::lean::elab::info_tree::types::Info, MVarId>,
) -> crate::elab::info_tree::main::InfoOrHole {
    use crate::elab::info_tree::main::InfoOrHole;
    use lean_types::init::core::SumView;
    match r.view() {
        SumView::Inl { val } => InfoOrHole::Info(val.clone()),
        SumView::Inr { val } => InfoOrHole::Hole(val.clone()),
        _ => unreachable!(),
    }
}

/// `addTermInfo stx e expectedType? lctx? elaborator isBinder force isDisplayableTerm`: `e`'s
/// term info node (or, in a pattern unless forced, `e` annotated with `stx`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.addTermInfo", boxed)]
pub fn add_term_info(
    m: &mut TermM<'_>,
    stx: Syntax,
    e: Expr,
    expected_type_q: LOption<Expr>,
    lctx_q: LOption<lean_types::lean::local_context::LocalContext>,
    elaborator: Name,
    is_binder: bool,
    force: bool,
    is_displayable_term: bool,
) -> TermResult<Expr> {
    if m.ctx().in_pattern() && !force {
        return Ok(crate::data::vocab::expr3::mk_pattern_with_ref(e, stx));
    }
    let (stx2, e2, ty2, lctx2, el2) = (
        stx.clone(),
        e.clone(),
        expected_type_q.clone(),
        lctx_q.clone(),
        elaborator.clone(),
    );
    crate::elab::info_tree::main::with_info_context_(
        m,
        |_| Ok(()),
        move |m, _| {
            Ok(info_or_hole(mk_term_info(
                m,
                el2,
                stx2,
                e2,
                ty2,
                lctx2,
                is_binder,
                is_displayable_term,
            )?))
        },
        move |m| mk_partial_term_info(m, elaborator, stx, expected_type_q, lctx_q),
    )?;
    Ok(e)
}

/// `addTermInfo' …`: `addTermInfo`, discarding its result.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.addTermInfo'", boxed)]
pub fn add_term_info_prime(
    m: &mut TermM<'_>,
    stx: Syntax,
    e: Expr,
    expected_type_q: LOption<Expr>,
    lctx_q: LOption<lean_types::lean::local_context::LocalContext>,
    elaborator: Name,
    is_binder: bool,
    is_displayable_term: bool,
) -> TermResult<()> {
    add_term_info(
        m,
        stx,
        e,
        expected_type_q,
        lctx_q,
        elaborator,
        is_binder,
        false,
        is_displayable_term,
    )?;
    Ok(())
}

/// `withInfoContext' stx x mkInfo mkInfoOnError` in `TermElabM`: in a pattern, `x`'s value
/// annotated with `stx`; otherwise `Elab.withInfoContext'`.
#[lean_obj::lean_export("Lean.Elab.Term.withInfoContext'", boxed)]
pub fn with_info_context_prime(
    m: &mut TermM<'_>,
    stx: Syntax,
    x: Obj,
    mk_info: Obj,
    mk_info_on_error: Obj,
) -> TermResult<Expr> {
    if m.ctx().in_pattern() {
        let e = Expr::from_obj(run(m, &x)?);
        return Ok(crate::data::vocab::expr3::mk_pattern_with_ref(e, stx));
    }
    crate::elab::info_tree::main::with_info_context_(
        m,
        |m| Ok(Expr::from_obj(run(m, &x)?)),
        |m, e| {
            let r = Closure::cast_ref(&mk_info)
                .call(m, vec![e.clone().into_obj()])
                .map_err(Exception::from_obj)?;
            Ok(info_or_hole(lean_types::init::core::Sum::from_obj(r)))
        },
        |m| {
            Ok(lean_types::lean::elab::info_tree::types::Info::from_obj(
                run(m, &mk_info_on_error)?,
            ))
        },
    )
}

/// `withTermInfoContext' elaborator stx x expectedType? lctx? isBinder isDisplayableTerm`: `x`
/// under a term info node for `stx`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.withTermInfoContext'", boxed)]
pub fn with_term_info_context_prime(
    m: &mut TermM<'_>,
    elaborator: Name,
    stx: Syntax,
    x: Obj,
    expected_type_q: LOption<Expr>,
    lctx_q: LOption<lean_types::lean::local_context::LocalContext>,
    is_binder: bool,
    is_displayable_term: bool,
) -> TermResult<Expr> {
    if m.ctx().in_pattern() {
        let e = Expr::from_obj(run(m, &x)?);
        return Ok(crate::data::vocab::expr3::mk_pattern_with_ref(e, stx));
    }
    let (el2, stx2, ty2, lctx2) = (
        elaborator.clone(),
        stx.clone(),
        expected_type_q.clone(),
        lctx_q.clone(),
    );
    crate::elab::info_tree::main::with_info_context_(
        m,
        |m| Ok(Expr::from_obj(run(m, &x)?)),
        move |m, e| {
            Ok(info_or_hole(mk_term_info(
                m,
                el2,
                stx2,
                e.clone(),
                ty2,
                lctx2,
                is_binder,
                is_displayable_term,
            )?))
        },
        move |m| mk_partial_term_info(m, elaborator, stx, expected_type_q, lctx_q),
    )
}

/// Whether `Core.tryCatch` lets `ex` through uncaught (interrupts and runtime exceptions).
fn uncatchable(ex: &Exception) -> bool {
    crate::env::exception::is_interrupt(ex) || crate::env::core_m::is_runtime(ex.clone())
}

type TermElabEntry = lean_types::lean::keyed_decls_attribute::AttributeEntry<Obj>;

/// `elabUsingElabFnsAux s stx expectedType? catchExPostpone elabFns`: the first elaborator that
/// supports `stx` (each recorded in the info tree); errors become `sorry` when allowed, a
/// postponement restores `s` and postpones `stx`, and an unsupported-syntax signal restores `s`
/// and tries the next one.
/// Direct Rust entry signature of a built-in `TermElab` registered via `#[builtin_term_elab]`.
pub(crate) type DirectTermElab = fn(&mut TermM<'_>, Syntax, LOption<Expr>) -> TermResult<Expr>;

static DIRECT_TERM_ELABS: crate::sync::RwLock<rustc_hash::FxHashMap<usize, DirectTermElab>> =
    crate::sync::RwLock::new(rustc_hash::FxHashMap::with_hasher(
        rustc_hash::FxBuildHasher,
    ));
static DIRECT_TERM_ELABS_GEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

std::thread_local! {
    static TLS_DIRECT_TERM_ELABS: std::cell::RefCell<(u64, rustc_hash::FxHashMap<usize, DirectTermElab>)> =
        std::cell::RefCell::new((0, rustc_hash::FxHashMap::default()));
}

/// Records the exact `Shared` closure object address of a built-in Rust `TermElab` so
/// `elab_using_elab_fns_aux` can call it directly without packing monad args through `Closure::call`.
pub(crate) fn register_direct_term_elab(closure_addr: usize, f: DirectTermElab) {
    let mut map = DIRECT_TERM_ELABS.write().unwrap_or_else(|e| e.into_inner());
    map.insert(closure_addr, f);
    DIRECT_TERM_ELABS_GEN.fetch_add(1, std::sync::atomic::Ordering::Release);
}

#[inline]
fn lookup_direct_term_elab(closure_addr: usize) -> Option<DirectTermElab> {
    let ver = DIRECT_TERM_ELABS_GEN.load(std::sync::atomic::Ordering::Acquire);
    TLS_DIRECT_TERM_ELABS.with(|cell| {
        let mut guard = cell.borrow_mut();
        if guard.0 != ver {
            let map = DIRECT_TERM_ELABS.read().unwrap_or_else(|e| e.into_inner());
            guard.1 = map.clone();
            guard.0 = ver;
        }
        guard.1.get(&closure_addr).copied()
    })
}

#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabUsingElabFnsAux",
    boxed
)]
pub fn elab_using_elab_fns_aux(
    m: &mut TermM<'_>,
    s: lean_types::lean::elab::term::term_elab_m::TermSavedState,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    catch_ex_postpone: bool,
    elab_fns: List<TermElabEntry>,
) -> TermResult<Expr> {
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, OLeanEntryApi};
    for elab_fn in elab_fns.iter() {
        let decl_name = elab_fn.to_o_lean_entry().decl_name().clone();
        let value = elab_fn.value().clone();
        let direct = lookup_direct_term_elab(value.addr());
        let r = with_term_info_context_r(m, decl_name, stx.clone(), expected_type_q.clone(), |m| {
            let r = if let Some(f) = direct {
                f(m, stx.clone(), expected_type_q.clone())
            } else {
                Closure::cast_ref(&value)
                    .call(
                        m,
                        vec![stx.clone().into_obj(), expected_type_q.clone().into_obj()],
                    )
                    .map(Expr::from_obj)
                    .map_err(Exception::from_obj)
            };
            let ex = match r {
                Ok(e) => return Ok(e),
                Err(ex) => ex,
            };
            if uncatchable(&ex) {
                return Err(ex);
            }
            let err_to_sorry = m.ctx().err_to_sorry();
            match ex.view() {
                ExceptionView::Error { .. } => {
                    if err_to_sorry {
                        exception_to_sorry(m, ex, expected_type_q.clone())
                    } else {
                        Err(ex)
                    }
                }
                _ => {
                    if err_to_sorry && crate::elab::exception::is_abort_term_exception(&ex) {
                        exception_to_sorry(m, ex, expected_type_q.clone())
                    } else if crate::elab::exception::is_unsupported_syntax_exception(&ex) {
                        Err(ex)
                    } else if catch_ex_postpone
                        && crate::elab::exception::is_postpone_exception(&ex)
                    {
                        crate::elab::term::term_elab_m::saved_state_restore(m, s.clone(), false)?;
                        crate::elab::term::term_elab_m::postpone_elab_term_core(
                            m,
                            stx.clone(),
                            expected_type_q.clone(),
                        )
                    } else {
                        Err(ex)
                    }
                }
            }
        });
        match r {
            Ok(e) => return Ok(e),
            Err(ex) => {
                if !uncatchable(&ex) && crate::elab::exception::is_unsupported_syntax_exception(&ex)
                {
                    // `s.restore` also removes the info tree created above.
                    crate::elab::term::term_elab_m::saved_state_restore(m, s.clone(), false)?;
                    continue;
                }
                return Err(ex);
            }
        }
    }
    let msg = MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "unexpected syntax",
        )),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(stx)),
    );
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// `elabUsingElabFns stx expectedType? catchExPostpone`: `stx` elaborated by the elaborators
/// registered for its kind.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabUsingElabFns",
    boxed
)]
pub fn elab_using_elab_fns(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    catch_ex_postpone: bool,
) -> TermResult<Expr> {
<<<<<<< branch
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    elab_using_elab_fns_with_kind(m, stx, &k, expected_type_q, catch_ex_postpone)
}

pub(crate) fn elab_using_elab_fns_with_kind(
    m: &mut TermM<'_>,
    stx: Syntax,
    _k: &Name,
    expected_type_q: LOption<Expr>,
    catch_ex_postpone: bool,
) -> TermResult<Expr> {
||||||| base
=======
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    elab_using_elab_fns_with_kind(m, stx, &k, expected_type_q, catch_ex_postpone)
}

pub(crate) fn elab_using_elab_fns_with_kind(
    m: &mut TermM<'_>,
    stx: Syntax,
    k: &Name,
    expected_type_q: LOption<Expr>,
    catch_ex_postpone: bool,
) -> TermResult<Expr> {
>>>>>>> main
    use lean_types::lean::core_m::StateApi as _;
    let s = crate::elab::term::term_elab_m::save_state(m)?;
    let env = m.inner().inner().with_state(|st| st.env().clone());
    let attr = crate::lean_globals::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get();
    let elab_fns = crate::env::keyed_decls_attribute::get_entries(attr, env, k);
    if elab_fns.is_nil() {
        let msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "elaboration function for `",
                    )),
                    crate::data::vocab::message::message_of_name(k.clone()),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "` has not been implemented",
                )),
            ),
            crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
                stx,
            )),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    elab_using_elab_fns_aux(m, s, stx, expected_type_q, catch_ex_postpone, elab_fns)
}

/// `withTermInfoContext' elaborator stx x expectedType?` for a Rust action `x`.
fn with_term_info_context_r(
    m: &mut TermM<'_>,
    elaborator: Name,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<Expr>,
) -> TermResult<Expr> {
    if m.ctx().in_pattern() {
        let e = x(m)?;
        return Ok(crate::data::vocab::expr3::mk_pattern_with_ref(e, stx));
    }
    let (el2, stx2, ty2) = (elaborator.clone(), stx.clone(), expected_type_q.clone());
    crate::elab::info_tree::main::with_info_context_(
        m,
        x,
        move |m, e| {
            Ok(info_or_hole(mk_term_info(
                m,
                el2,
                stx2,
                e.clone(),
                ty2,
                LOption::none(),
                false,
                false,
            )?))
        },
        move |m| mk_partial_term_info(m, elaborator, stx, expected_type_q, LOption::none()),
    )
}

/// `useImplicitLambda stx expectedType?`: whether `stx` gets implicit lambdas for an expected
/// type `{a : α} → β` or `[a : α] → β` (normalized), or must postpone (a local without type).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.useImplicitLambda",
    boxed
)]
pub fn use_implicit_lambda(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<lean_types::lean::elab::term::term_elab_m::UseImplicitLambdaResult> {
    use lean_types::lean::elab::term::term_elab_m::{
        UseImplicitLambdaResult as R, UseImplicitLambdaResultApi,
    };
    use lean_types::lean::expr::BinderInfo;
    if crate::elab::term::term_elab_m::block_implicit_lambda(stx.clone()) {
        return Ok(R::no());
    }
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return Ok(R::no());
    };
    if has_no_implicit_lambda_annotation(&expected_type) {
        return Ok(R::no());
    }
    let expected_type =
        crate::meta::meta_basic::exports::whnf_forall(m.inner_mut(), expected_type)?;
    let ExprView::ForallE { binder_info, .. } = expected_type.view() else {
        return Ok(R::no());
    };
    if !matches!(binder_info, BinderInfo::Implicit | BinderInfo::InstImplicit) {
        return Ok(R::no());
    }
    if let Some(x) = crate::elab::term::term_elab_m::is_local_ident_q(m, stx)?
        .get()
        .cloned()
    {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), x)?;
        if is_mvar_app(m, ty)? {
            return Ok(R::postpone());
        }
    }
    Ok(R::yes(expected_type))
}

/// `elabTerm stx expectedType? catchExPostpone implicitLambda`: `stx` elaborated at its own
/// reference.
#[lean_obj::lean_export("Lean.Elab.Term.elabTerm", boxed)]
pub fn elab_term(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    catch_ex_postpone: bool,
    implicit_lambda: bool,
) -> TermResult<Expr> {
    with_ref(m, &stx.clone(), |m| {
        elab_term_aux(m, expected_type_q, catch_ex_postpone, implicit_lambda, stx)
    })
}

/// `elabTermEnsuringType stx expectedType? catchExPostpone implicitLambda errorMsgHeader?`:
/// `stx` elaborated and coerced to the expected type; a failed coercion becomes `sorry` when
/// errors may.
#[lean_obj::lean_export("Lean.Elab.Term.elabTermEnsuringType", boxed)]
pub fn elab_term_ensuring_type(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
    catch_ex_postpone: bool,
    implicit_lambda: bool,
    error_msg_header_q: LOption<LString>,
) -> TermResult<Expr> {
    use lean_types::lean::exception::ExceptionView;
    let e = elab_term(
        m,
        stx.clone(),
        expected_type_q.clone(),
        catch_ex_postpone,
        implicit_lambda,
    )?;
    let ty = expected_type_q.clone();
    try_catch(
        m,
        |m| {
            with_ref(m, &stx, |m| {
                crate::elab::term::term_elab_m::ensure_has_type(
                    m,
                    ty,
                    e,
                    error_msg_header_q,
                    LOption::none(),
                )
            })
        },
        |m, ex| {
            if m.ctx().err_to_sorry() && matches!(ex.view(), ExceptionView::Error { .. }) {
                with_ref(m, &stx, |m| exception_to_sorry(m, ex, expected_type_q))
            } else {
                Err(ex)
            }
        },
    )
}

/// `commitIfNoErrors? x`: `x`'s value when it logs no error and throws nothing (its messages kept
/// after the earlier ones), else `none` with the state restored.
#[lean_obj::lean_export("Lean.Elab.Term.commitIfNoErrors?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn commit_if_no_errors_q(m: &mut TermM<'_>, x: Obj) -> TermResult<LOption<Obj>> {
    use lean_types::lean::core_m::{SavedStateApi as _, StateApi as _};
    use lean_types::lean::elab::term::term_elab_m::TermSavedStateApi as _;
    use lean_types::lean::meta::basic::SavedStateApi as _;
    let saved = crate::elab::term::term_elab_m::save_state(m)?;
    crate::env::core_m_ops::reset_message_log(m.inner_mut().inner_mut())?;
    let saved2 = saved.clone();
    try_catch(
        m,
        |m| {
            let a = run(m, &x)?;
            let errors = m
                .inner()
                .inner()
                .with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
            if errors {
                crate::elab::term::term_elab_m::saved_state_restore(m, saved.clone(), false)?;
                return Ok(LOption::none());
            }
            let old = saved.meta().core().to_state().messages().clone();
            let new = crate::env::core_m_ops::get_message_log(m.inner_mut().inner_mut())?;
            crate::env::core_m_ops::set_message_log(
                m.inner_mut().inner_mut(),
                crate::data::vocab::message::message_log_append(old, new),
            )?;
            Ok(LOption::some(a))
        },
        |m, _| {
            crate::elab::term::term_elab_m::saved_state_restore(m, saved2, false)?;
            Ok(LOption::none())
        },
    )
}

/// `postponeElabTerm stx expectedType?`: a placeholder metavariable for `stx`, elaborated later,
/// under a term info node.
#[lean_obj::lean_export("Lean.Elab.Term.postponeElabTerm", boxed)]
pub fn postpone_elab_term(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let (stx2, ty2) = (stx.clone(), expected_type_q.clone());
    with_term_info_context_r(m, Name::anonymous(), stx, expected_type_q, |m| {
        crate::elab::term::term_elab_m::postpone_elab_term_core(m, stx2, ty2)
    })
}

/// `mkPatternDeprecationHint declName newName` (private): in a pattern, the replacement of a
/// deprecated constant offered only if it can be used in patterns, and why not otherwise.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.mkPatternDeprecationHint",
    boxed
)]
pub fn mk_pattern_deprecation_hint(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    new_name: Name,
) -> TermResult<MessageData> {
    let env = m.inner().with_state(|s| {
        use lean_types::lean::core_m::StateApi as _;
        s.env().clone()
    });
    if crate::env::environment::is_constructor(env.clone(), new_name.clone())
        || crate::meta_match::match_::match_pattern_attr::has_match_pattern_attribute(
            &env, &new_name,
        )
    {
        return crate::elab::linter::deprecated::mk_ident_hint(m, &decl_name, &new_name);
    }
    let t =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    Ok(crate::data::vocab::message::message_note(crate::m!(
        t("`"),
        crate::data::vocab::message_format::of_const_name_port(new_name.clone(), true),
        t(
            "` is neither a constructor nor a `@[match_pattern]` definition, so it cannot be used in this pattern. Written as `"
        ),
        crate::data::vocab::message_format::string_to_message_data_port(
            crate::data::data::name::get_string_bang(&new_name)
        ),
        t("`, it would instead be a new pattern variable that matches every value.")
    )))
}

lean_obj::import! {
    /// `mkPatternDeprecationHint constName` as a closure (`DeprecationHint.custom`'s function).
    pap fn mk_pattern_deprecation_hint_pap(decl_name: Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Elab_Term_TermElabM_0__Lean_Elab_Term_mkPatternDeprecationHint___boxed" / 7;
}

/// `checkDeprecatedCore constName hint`: `Linter.checkDeprecatedAt` at the current ref; in a
/// pattern, the default hint becomes `mkPatternDeprecationHint`'s.
#[lean_obj::lean_export("Lean.Elab.Term.checkDeprecatedCore", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn check_deprecated_core(
    m: &mut TermM<'_>,
    const_name: Name,
    hint: lean_types::lean::linter::deprecated::DeprecationHint,
) -> TermResult<()> {
    use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintView};
    let hint = if m.ctx().in_pattern() && matches!(hint.view(), DeprecationHintView::Ident) {
        DeprecationHint::custom(
            mk_pattern_deprecation_hint_pap(const_name.clone().into_obj()).into_obj(),
        )
    } else {
        hint
    };
    let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut().inner_mut());
    crate::elab::linter::deprecated::check_deprecated_at(m.inner_mut(), &r, &const_name, hint)
}

/// `withoutCheckDeprecatedSynthetic x`: `x` reporting deprecated constants and syntax only at
/// syntax written by the user, when it reports them everywhere (`.all` becomes `.userWritten`).
pub fn without_check_deprecated_synthetic<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    use lean_types::lean::core_m::{ContextApi as _, DeprecationCheck};
    crate::elab::port_util::with_core_ctx_t(
        m,
        |ctx| {
            if matches!(ctx.check_deprecated(), DeprecationCheck::All) {
                ctx.with_check_deprecated(DeprecationCheck::UserWritten)
            } else {
                ctx
            }
        },
        x,
    )
}

/// `mkConst constName explicitLevels`: the constant with the explicit universe levels, then fresh
/// universe metavariables for the rest.
#[lean_obj::lean_export("Lean.Elab.Term.mkConst", boxed)]
pub fn mk_const(
    m: &mut TermM<'_>,
    const_name: Name,
    explicit_levels: List<lean_types::lean::level::Level>,
) -> TermResult<Expr> {
    use lean_types::lean::declaration::ConstantValApi;
    check_deprecated_core(
        m,
        const_name.clone(),
        lean_types::lean::linter::deprecated::DeprecationHint::none(),
    )?;
    let cinfo = get_const_val(m, const_name.clone())?;
    let n_explicit = explicit_levels.iter().count();
    let n_params = cinfo.level_params().iter().count();
    if n_explicit > n_params {
        let msg = MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "too many explicit universe levels for `",
                )),
                crate::data::vocab::message::message_of_name(const_name),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new("`")),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    let missing = lean_obj::Nat::from_u64((n_params - n_explicit) as u64);
    let us = crate::meta::meta_basic::exports::mk_fresh_level_mvars(m.inner_mut(), missing)?;
    let mut levels: Vec<lean_types::lean::level::Level> = explicit_levels.iter().cloned().collect();
    levels.extend(us.iter().cloned());
    Ok(crate::data::vocab::expr::mk_const(
        const_name,
        List::from_vec(levels),
    ))
}

/// `checkDeprecated ref e`: the deprecation linter on `e`'s head constant, at `ref`.
#[lean_obj::lean_export("Lean.Elab.Term.checkDeprecated", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn check_deprecated(m: &mut TermM<'_>, r: &Syntax, e: &Expr) -> TermResult<()> {
    let f = crate::data::vocab::expr::get_app_fn(e);
    if let ExprView::Const { decl_name, .. } = f.view() {
        let decl_name = decl_name.clone();
        return with_ref(m, r, |m| {
            check_deprecated_core(
                m,
                decl_name,
                lean_types::lean::linter::deprecated::DeprecationHint::ident(),
            )
        });
    }
    Ok(())
}

/// `throwInvalidExplicitUniversesForLocal e`.
#[lean_obj::lean_export("Lean.Elab.Term.throwInvalidExplicitUniversesForLocal", erased = [0], boxed, red_arg(x1, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn throw_invalid_explicit_universes_for_local(m: &mut TermM<'_>, e: Expr) -> TermResult<Obj> {
    let msg = MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "invalid use of explicit universe parameters, `",
            )),
            crate::data::vocab::message_format::of_expr_port(e),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "` is a local variable",
        )),
    );
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)
}

/// `mkConsts candidates explicitLevels` (deprecation checks off): each candidate constant with
/// its projections; the levels go to the constant unless there are projections. Built by
/// consing, so the order is reversed.
#[allow(clippy::type_complexity)]
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.mkConsts", boxed)]
pub fn mk_consts(
    m: &mut TermM<'_>,
    candidates: List<lean_types::Prod<Name, List<LString>>>,
    explicit_levels: List<lean_types::lean::level::Level>,
) -> TermResult<
    List<
        lean_types::Prod<
            Expr,
            lean_types::Prod<List<LString>, List<lean_types::lean::level::Level>>,
        >,
    >,
> {
    let mut result = List::nil();
    for cand in candidates.iter() {
        let (decl_name, projs) = (cand.fst().clone(), cand.snd().clone());
        let (const_levels, proj_levels) = if projs.is_nil() {
            (explicit_levels.clone(), List::nil())
        } else {
            (List::nil(), explicit_levels.clone())
        };
        let c = without_check_deprecated(m, |m| mk_const(m, decl_name, const_levels))?;
        result = List::cons(
            lean_types::Prod::new(c, lean_types::Prod::new(projs, proj_levels)),
            result,
        );
    }
    Ok(result)
}

type Resolution =
    lean_types::Prod<Expr, lean_types::Prod<List<LString>, List<lean_types::lean::level::Level>>>;

/// `resolveName stx n preresolved explicitLevels expectedType?`: every resolution of `n` (a
/// local, a section variable a quotation captured, or global constants), with its projections and
/// the levels for the last one; records `stx`'s identifier completion info.
#[lean_obj::lean_export("Lean.Elab.Term.resolveName", boxed)]
pub fn resolve_name(
    m: &mut TermM<'_>,
    stx: Syntax,
    n: Name,
    preresolved: List<lean_types::init::prelude::Preresolved>,
    explicit_levels: List<lean_types::lean::level::Level>,
    expected_type_q: LOption<Expr>,
) -> TermResult<List<Resolution>> {
    use lean_types::Prod;
    use lean_types::init::prelude::PreresolvedView;
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
    let lctx = m.inner().ctx().lctx().clone();
    let id = slean_init::core_data::init::prelude::syntax_get_id(&stx);
    crate::elab::info_tree::main::add_completion_info(
        m,
        CompletionInfo::id(stx, id, false, lctx, expected_type_q),
    );
    let process_local =
        |m: &mut TermM<'_>, e: Expr, projs: List<LString>| -> TermResult<List<Resolution>> {
            if projs.is_nil() {
                if explicit_levels.is_nil() {
                    Ok(List::cons(
                        Prod::new(e, Prod::new(List::nil(), List::nil())),
                        List::nil(),
                    ))
                } else {
                    throw_invalid_explicit_universes_for_local(m, e)
                        .map(|_| unreachable!("throwError returns no value"))
                }
            } else {
                Ok(List::cons(
                    Prod::new(e, Prod::new(projs, explicit_levels.clone())),
                    List::nil(),
                ))
            }
        };
    if let Some(p) = resolve_local_name(m, n.clone())?.get().cloned() {
        return process_local(m, p.fst().clone(), p.snd().clone());
    }
    let pre: Vec<Prod<Name, List<LString>>> = preresolved
        .iter()
        .filter_map(|p| match p.view() {
            PreresolvedView::Decl { n, fields } => Some(Prod::new(n.clone(), fields.clone())),
            _ => None,
        })
        .collect();
    // A section variable a quotation captured shadows the global declarations.
    for p in &pre {
        if let Some(e) = section_fvar(m, p.fst()) {
            return process_local(m, e, p.snd().clone());
        }
    }
    let candidates = if pre.is_empty() {
        crate::meta::reserved_name_action::realize_global_name(m.inner_mut().inner_mut(), n)?
    } else {
        List::from_vec(pre)
    };
    mk_consts(m, candidates, explicit_levels)
}

/// `addDotCompletionInfo stx e expectedType?`: `e` recorded as a dot-completion target.
#[lean_obj::lean_export("Lean.Elab.Term.addDotCompletionInfo", boxed)]
pub fn add_dot_completion_info(
    m: &mut TermM<'_>,
    stx: Syntax,
    e: Expr,
    expected_type_q: LOption<Expr>,
) -> TermResult<()> {
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi, ElabInfo, ElabInfoApi, TermInfo, TermInfoApi,
    };
    let lctx = m.inner().ctx().lctx().clone();
    let ti = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx),
        lctx,
        expected_type_q.clone(),
        e,
        false,
        false,
    );
    crate::elab::info_tree::main::add_completion_info(m, CompletionInfo::dot(ti, expected_type_q));
    Ok(())
}

/// `resolveId? stx kind withInfo`: the unique resolution of the identifier `stx` without
/// projections (with its term info when asked), `none` when there is none; ambiguity is an error.
#[lean_obj::lean_export("Lean.Elab.Term.resolveId?", boxed)]
pub fn resolve_id_q(
    m: &mut TermM<'_>,
    stx: Syntax,
    kind: LString,
    with_info: bool,
) -> TermResult<LOption<Expr>> {
    use lean_types::init::prelude::SyntaxView;
    with_ref(m, &stx.clone(), |m| {
        let SyntaxView::Ident {
            val, preresolved, ..
        } = stx.view()
        else {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                LString::new("identifier expected"),
            );
            return crate::core::rt::monad_env::throw_error(m, msg);
        };
        let (val, preresolved) = (val.clone(), preresolved.clone());
        let stx2 = stx.clone();
        let rs = try_catch(
            m,
            |m| resolve_name(m, stx2, val, preresolved, List::nil(), LOption::none()),
            |_, _| Ok(List::nil()),
        )?;
        let fs: Vec<Expr> = rs
            .iter()
            .filter(|r| r.snd().fst().is_nil())
            .map(|r| r.fst().clone())
            .collect();
        match fs.as_slice() {
            [] => Ok(LOption::none()),
            [f] => {
                let f = if with_info {
                    add_term_info(
                        m,
                        stx.clone(),
                        f.clone(),
                        LOption::none(),
                        LOption::none(),
                        Name::anonymous(),
                        false,
                        false,
                        false,
                    )?
                } else {
                    f.clone()
                };
                check_deprecated(m, &stx, &f)?;
                Ok(LOption::some(f))
            }
            _ => {
                let msgs = List::from_vec(
                    fs.iter()
                        .map(|f| crate::data::vocab::message_format::of_expr_port(f.clone()))
                        .collect(),
                );
                let msg = MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            crate::data::vocab::message_format::string_to_message_data_port(
                                LString::new("ambiguous "),
                            ),
                            crate::data::vocab::message_format::string_to_message_data_port(kind),
                        ),
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new(", use fully qualified name, possible interpretations "),
                        ),
                    ),
                    crate::data::vocab::message::message_of_list(msgs),
                );
                crate::core::rt::monad_env::throw_error(m, msg)
            }
        }
    })
}

/// `resolveName' ident explicitLevels expectedType?`: `resolveName` with identifiers for the
/// main part and each projection, positioned from `ident`.
#[allow(clippy::type_complexity)]
#[lean_obj::lean_export("Lean.Elab.Term.resolveName'", boxed)]
pub fn resolve_name_prime(
    m: &mut TermM<'_>,
    ident: Syntax,
    explicit_levels: List<lean_types::lean::level::Level>,
    expected_type_q: LOption<Expr>,
) -> TermResult<
    lean_types::Prod<
        Name,
        List<
            lean_types::Prod<
                Expr,
                lean_types::Prod<
                    Syntax,
                    lean_types::Prod<List<Syntax>, List<lean_types::lean::level::Level>>,
                >,
            >,
        >,
    >,
> {
    use lean_types::Prod;
    use lean_types::init::prelude::SyntaxView;
    let SyntaxView::Ident {
        val, preresolved, ..
    } = ident.view()
    else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "identifier expected",
        ));
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    let (n, preresolved) = (val.clone(), preresolved.clone());
    let r = resolve_name(
        m,
        ident.clone(),
        n.clone(),
        preresolved,
        explicit_levels,
        expected_type_q,
    )?;
    let mut rc = Vec::new();
    for x in r.iter() {
        let (c, fields, levels) = (
            x.fst().clone(),
            x.snd().fst().clone(),
            x.snd().snd().clone(),
        );
        let n_fields = lean_obj::Nat::from_u64(fields.iter().count() as u64);
        let ids =
            crate::data::vocab::syntax::ident_components(ident.clone(), &LOption::some(n_fields));
        let mut it = ids.iter();
        let head = it
            .next()
            .expect("identComponents gives at least the identifier")
            .clone();
        let tail = List::from_vec(it.cloned().collect());
        rc.push(Prod::new(c, Prod::new(head, Prod::new(tail, levels))));
    }
    Ok(Prod::new(n, List::from_vec(rc)))
}

/// `universeConstraintsCheckpoint x`: `x`, then an attempt at the postponed universe constraints
/// (stuck ones are kept).
#[lean_obj::lean_export("Lean.Elab.Term.universeConstraintsCheckpoint", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn universe_constraints_checkpoint(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    let a = run(m, &x)?;
    crate::meta::meta_basic::exports::process_postponed(m.inner_mut(), true, true)?;
    Ok(a)
}

/// `applyAttributesAt declName attrs applicationTime`.
#[lean_obj::lean_export("Lean.Elab.Term.applyAttributesAt", boxed, repr(x2 = u8))]
pub fn apply_attributes_at(
    m: &mut TermM<'_>,
    decl_name: Name,
    attrs: LArray<lean_types::lean::elab::attributes::Attribute>,
    application_time: lean_types::lean::attributes::AttributeApplicationTime,
) -> TermResult<()> {
    use lean_types::BoxedApi;
    apply_attributes_core(
        m,
        decl_name,
        attrs,
        LOption::some(lean_types::Boxed::new(application_time)),
    )?;
    Ok(())
}

/// `applyAttributes declName attrs`: the attributes at every application time.
#[lean_obj::lean_export("Lean.Elab.Term.applyAttributes", boxed)]
pub fn apply_attributes(
    m: &mut TermM<'_>,
    decl_name: Name,
    attrs: LArray<lean_types::lean::elab::attributes::Attribute>,
) -> TermResult<()> {
    apply_attributes_core(m, decl_name, attrs, LOption::none())?;
    Ok(())
}

/// `mkTypeMismatchError header? e eType expectedType`.
#[lean_obj::lean_export("Lean.Elab.Term.mkTypeMismatchError", boxed, red_arg(x0 borrowed, x1, x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn mk_type_mismatch_error(
    m: &mut lean_types::monad::MetaM<'_>,
    header_q: &LOption<MessageData>,
    e: Expr,
    e_type: Expr,
    expected_type: Expr,
) -> TermResult<MessageData> {
    let header = match header_q.get() {
        Some(h) => MessageData::compose(
            h.clone(),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(" ")),
        ),
        None => MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Type mismatch",
                )),
                crate::data::vocab::message_format::indent_expr_port(e),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new("\n")),
        ),
    };
    let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
        m,
        e_type,
        expected_type,
        LOption::none(),
        &LArray::new(),
    )?;
    Ok(MessageData::compose(header, msg))
}

/// `throwTypeMismatchError header? expectedType eType e f? extraMsg?` (`extraMsg?` unused, as in
/// Lean).
#[lean_obj::lean_export("Lean.Elab.Term.throwTypeMismatchError", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn throw_type_mismatch_error(
    m: &mut lean_types::monad::MetaM<'_>,
    header_q: &LOption<MessageData>,
    expected_type: Expr,
    e_type: Expr,
    e: Expr,
    f_q: LOption<Expr>,
    _extra_msg_q: &LOption<MessageData>,
) -> TermResult<Obj> {
    match f_q.get().cloned() {
        None => {
            let msg = mk_type_mismatch_error(m, header_q, e, e_type, expected_type)?;
            let msg = MessageData::compose(
                msg,
                crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::nil(),
                ),
            );
            meta_throw_error(m, msg)
        }
        Some(f) => crate::meta::check::exports::throw_app_type_mismatch(m, f, e),
    }
}

/// `withLCtx lctx {} x` in `TermElabM`: `x` in the local context `lctx` with no local instances.
fn with_lctx_no_insts<T>(
    m: &mut TermM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let meta_ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
        LArray::new(),
    );
    with_meta_ctx(m, &meta_ctx, x)
}

fn text_md(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn line_md() -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::line())
}

static ELAB_SYNTH_PLACEHOLDER: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "synthPlaceholder"]));

/// `MVarErrorInfo.logError info extraMsg?`: the error for an unassigned metavariable (an implicit
/// argument, a placeholder or a custom message), with the argument name when known.
#[lean_obj::lean_export("Lean.Elab.Term.MVarErrorInfo.logError", boxed)]
pub fn mvar_error_info_log_error(
    m: &mut TermM<'_>,
    info: lean_types::lean::elab::term::term_elab_m::MVarErrorInfo,
    extra_msg_q: LOption<MessageData>,
) -> TermResult<()> {
    use crate::core::rt::log::log_error_at as term_log_error_at;
    use lean_types::lean::elab::term::term_elab_m::{MVarErrorInfoApi, MVarErrorKindView};
    let mvar_id = info.mvar_id().clone();
    let r = info.r#ref().clone();
    let append_extra = |msg: MessageData| match extra_msg_q.get() {
        None => msg,
        Some(extra) => crate::data::vocab::message::compose_preserving_kind(msg, extra.clone()),
    };
    let add_arg_name = |m: &mut TermM<'_>, msg: MessageData, extra: &str| -> MessageData {
        let names = m.with_state(|s| s.mvar_arg_names().clone());
        match tree_get(&names, mvar_id.as_obj(), mvar_id_cmp) {
            None => msg,
            Some(arg_name) => {
                let arg_name = Name::cast_ref(arg_name).clone();
                if slean_init::core_data::init::prelude::name_has_macro_scopes(&arg_name) {
                    msg
                } else {
                    MessageData::compose(
                        MessageData::compose(msg, text_md(extra)),
                        MessageData::compose(
                            MessageData::compose(
                                text_md(" `"),
                                crate::data::vocab::message::message_of_name(arg_name),
                            ),
                            text_md("`"),
                        ),
                    )
                }
            }
        }
    };
    let context = |msg: MessageData| {
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(MessageData::compose(msg, line_md()), text_md("context:")),
                line_md(),
            ),
            MessageData::of_goal(mvar_id.clone()),
        )
    };
    match info.kind().view() {
        MVarErrorKindView::ImplicitArg { lctx, ctx } => {
            let (lctx, app) = (lctx.clone(), ctx.clone());
            with_lctx_no_insts(m, lctx, |m| {
                let app = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, app)?;
                let msg = add_arg_name(
                    m,
                    text_md("don't know how to synthesize implicit argument"),
                    "",
                );
                let msg = MessageData::compose(
                    msg,
                    crate::data::vocab::message_format::indent_expr_port(
                        crate::data::vocab::expr3::set_app_pp_explicit_for_exposing_mvars(app),
                    ),
                );
                term_log_error_at(m, &r, append_extra(context(msg)))?;
                Ok(())
            })
        }
        MVarErrorKindView::Hole => {
            let msg = add_arg_name(
                m,
                text_md("don't know how to synthesize placeholder"),
                " for argument",
            );
            let msg = MessageData::tagged(
                ELAB_SYNTH_PLACEHOLDER.get().clone(),
                append_extra(context(msg)),
            );
            term_log_error_at(m, &r, msg)?;
            Ok(())
        }
        MVarErrorKindView::Custom { msg_data } => {
            term_log_error_at(m, &r, append_extra(msg_data.clone()))?;
            Ok(())
        }
        _ => unreachable!(),
    }
}

/// `logUnassignedUsingErrorInfos pendingMVarIds extraMsg?`: the errors of the error infos whose
/// metavariables depend on a pending one (only when no error was logged before); whether there
/// were any.
#[lean_obj::lean_export("Lean.Elab.Term.logUnassignedUsingErrorInfos", boxed)]
pub fn log_unassigned_using_error_infos(
    m: &mut TermM<'_>,
    pending_mvar_ids: &LArray<MVarId>,
    extra_msg_q: LOption<MessageData>,
) -> TermResult<bool> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::term::term_elab_m::MVarErrorInfoApi;
    if pending_mvar_ids.is_empty() {
        return Ok(false);
    }
    let name_eq = |a: &MVarId, b: &MVarId| {
        <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
    };
    let has_other_errors = m
        .inner()
        .inner()
        .with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
    let mut has_new_errors = false;
    let mut already_visited: Vec<MVarId> = Vec::new();
    let mut errors = Vec::new();
    let infos = m.with_state(|s| s.mvar_error_infos().clone());
    for info in infos.iter() {
        let mvar_id = info.mvar_id().clone();
        if already_visited.iter().any(|v| name_eq(v, &mvar_id)) {
            continue;
        }
        already_visited.push(mvar_id.clone());
        let deps = crate::meta::collect_mvars::exports::get_mvars(
            m.inner_mut(),
            crate::data::vocab::expr::mk_mvar(mvar_id),
        )?;
        if deps
            .iter()
            .any(|d| pending_mvar_ids.iter().any(|p| name_eq(p, d)))
        {
            if !has_other_errors {
                errors.push(info.clone());
            }
            has_new_errors = true;
        }
    }
    for error in errors {
        let mvar_id = error.mvar_id().clone();
        let extra = extra_msg_q.clone();
        with_mvar_context(m, &mvar_id, |m| mvar_error_info_log_error(m, error, extra))?;
    }
    Ok(has_new_errors)
}

/// `LevelMVarErrorInfo.logError info`: the error for unassigned universe metavariables, with
/// them exposed in the expression.
#[lean_obj::lean_export("Lean.Elab.Term.LevelMVarErrorInfo.logError", boxed)]
pub fn level_mvar_error_info_log_error(
    m: &mut TermM<'_>,
    info: lean_types::lean::elab::term::term_elab_m::LevelMVarErrorInfo,
) -> TermResult<()> {
    use lean_types::lean::elab::term::term_elab_m::LevelMVarErrorInfoApi;
    let lctx = info.lctx().clone();
    with_lctx_no_insts(m, lctx, |m| {
        let e = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, info.expr().clone())?;
        let e2 = crate::elab::term::term_elab_m::expose_level_mvars(m.inner_mut(), e)?;
        let msg = match info.msg_data_q().get() {
            Some(msg) => msg.clone(),
            None => text_md("don't know how to synthesize universe level metavariables"),
        };
        let msg = MessageData::compose(
            msg,
            crate::data::vocab::message_format::indent_expr_port(e2),
        );
        crate::core::rt::log::log_error_at(m, info.r#ref(), msg)?;
        Ok(())
    })
}

/// `withoutErrToSorryImp x`: `x` without turning errors into `sorry`.
#[lean_obj::lean_export("Lean.Elab.Term.withoutErrToSorryImp", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_err_to_sorry_imp(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    with_reader(m, |c| c.with_err_to_sorry(false), &x)
}

/// `withoutHeedElabAsElimImp x`: `x` ignoring `elab_as_elim`.
#[lean_obj::lean_export("Lean.Elab.Term.withoutHeedElabAsElimImp", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_heed_elab_as_elim_imp(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    with_reader(m, |c| c.with_heed_elab_as_elim(false), &x)
}

static PP_MACRO_STACK: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["pp", "macroStack"]));

/// `withoutMacroStackAtErr x`: `x` with `pp.macroStack` off in its errors.
#[lean_obj::lean_export("Lean.Elab.Term.withoutMacroStackAtErr", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_macro_stack_at_err(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    let core_ctx = m.inner().inner().ctx().clone();
    let opts = crate::data::data::options::set_bool(
        core_ctx.to_cold().options().clone(),
        PP_MACRO_STACK.get().clone(),
        false,
    );
    let core_ctx = crate::env::core_m_ops::context_set_options(core_ctx, opts);
    with_core_ctx(m, &core_ctx, |m| run(m, &x))
}

/// `tryPostponeIfHasMVars expectedType? msg`: the instantiated expected type; when it still has
/// metavariables, postpone, or (when postponing is not allowed) the error `msg`.
#[lean_obj::lean_export("Lean.Elab.Term.tryPostponeIfHasMVars", boxed)]
pub fn try_postpone_if_has_mvars(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
    msg: LString,
) -> TermResult<Expr> {
    match try_postpone_if_has_mvars_q(m, expected_type_q.clone())?.get() {
        Some(t) => Ok(t.clone()),
        None => {
            // `ToMessageData (Option Expr)`.
            let ty = match expected_type_q.get() {
                Some(e) => crate::data::vocab::message_format::of_expr_port(e.clone()),
                None => crate::data::vocab::message_format::string_to_message_data_port(
                    LString::new("<not-available>"),
                ),
            };
            let m2 = MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(msg),
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        ", expected type contains metavariables",
                    )),
                ),
                crate::data::vocab::message::indent_d(ty),
            );
            crate::core::rt::monad_env::throw_error(m, m2)
        }
    }
}

/// `isLocalIdent? stx`: the local variable an identifier names (with no field accesses).
#[lean_obj::lean_export("Lean.Elab.Term.isLocalIdent?", boxed)]
pub fn is_local_ident_q(m: &mut TermM<'_>, stx: Syntax) -> TermResult<LOption<Expr>> {
    let lean_types::init::prelude::SyntaxView::Ident { val, .. } = stx.view() else {
        return Ok(LOption::none());
    };
    let r = resolve_local_name(m, val.clone())?;
    Ok(match r.get() {
        Some(p) if p.snd().is_nil() => LOption::some(p.fst().clone()),
        _ => LOption::none(),
    })
}

// ---------------------------------------------------------------------------------------------
// Implicit-lambda blocking and `ensureHasType`.

fn term_kind(s: &str) -> Name {
    crate::elab::options::name_of(&["Lean", "Parser", "Term", s])
}

static K_EXPLICIT: LeanLazy<Name> = LeanLazy::new(|| term_kind("explicit"));
static K_APP: LeanLazy<Name> = LeanLazy::new(|| term_kind("app"));
static K_FUN: LeanLazy<Name> = LeanLazy::new(|| term_kind("fun"));
static K_BASIC_FUN: LeanLazy<Name> = LeanLazy::new(|| term_kind("basicFun"));
static K_IMPLICIT_BINDER: LeanLazy<Name> = LeanLazy::new(|| term_kind("implicitBinder"));
static K_INST_BINDER: LeanLazy<Name> = LeanLazy::new(|| term_kind("instBinder"));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| term_kind("hole"));
static K_SYNTHETIC_HOLE: LeanLazy<Name> = LeanLazy::new(|| term_kind("syntheticHole"));
static K_BY_TACTIC: LeanLazy<Name> = LeanLazy::new(|| term_kind("byTactic"));
static K_TACTIC_SEQ: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["Lean", "Parser", "Tactic", "tacticSeq"]));
static K_NO_IMPLICIT_LAMBDA: LeanLazy<Name> = LeanLazy::new(|| term_kind("noImplicitLambda"));
static K_TYPE_ASCRIPTION: LeanLazy<Name> = LeanLazy::new(|| term_kind("typeAscription"));

fn stx_is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

fn stx_arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::from_u64(i))
}

/// `isExplicit stx`: `@f`.
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.isExplicit", boxed)]
pub fn is_explicit(stx: Syntax) -> bool {
    stx_is_of_kind(&stx, K_EXPLICIT.get())
}

/// `isExplicitApp stx`: `@f a ...`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.isExplicitApp",
    boxed
)]
pub fn is_explicit_app(stx: Syntax) -> bool {
    lean_types::externs::init::prelude::name_beq(
        &slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()),
        K_APP.get(),
    ) && is_explicit(stx_arg(&stx, 0))
}

/// `isLambdaWithImplicit stx`: `fun` with a `{}` or `[]` binder (and no type ascription).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.isLambdaWithImplicit",
    boxed
)]
pub fn is_lambda_with_implicit(stx: Syntax) -> bool {
    if !stx_is_of_kind(&stx, K_FUN.get()) {
        return false;
    }
    let basic = stx_arg(&stx, 1);
    if !stx_is_of_kind(&basic, K_BASIC_FUN.get()) {
        return false;
    }
    if !slean_init::core_data::init::prelude::syntax_matches_null(
        stx_arg(&basic, 1),
        &lean_obj::Nat::from_u64(0),
    ) {
        return false;
    }
    slean_init::core_data::init::prelude::syntax_get_args(&stx_arg(&basic, 0))
        .iter()
        .any(|b| {
            stx_is_of_kind(b, K_IMPLICIT_BINDER.get()) || stx_is_of_kind(b, K_INST_BINDER.get())
        })
}

/// `isHole stx`: `_` or `?x`.
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.isHole", boxed)]
pub fn is_hole(stx: Syntax) -> bool {
    stx_is_of_kind(&stx, K_HOLE.get()) || stx_is_of_kind(&stx, K_SYNTHETIC_HOLE.get())
}

/// `isTacticBlock stx`: `by tacs`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.isTacticBlock",
    boxed
)]
pub fn is_tactic_block(stx: Syntax) -> bool {
    stx_is_of_kind(&stx, K_BY_TACTIC.get()) && stx_is_of_kind(&stx_arg(&stx, 1), K_TACTIC_SEQ.get())
}

/// `isNoImplicitLambda stx`: `no_implicit_lambda% e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.isNoImplicitLambda",
    boxed
)]
pub fn is_no_implicit_lambda(stx: Syntax) -> bool {
    stx_is_of_kind(&stx, K_NO_IMPLICIT_LAMBDA.get())
}

/// `isTypeAscription stx`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.isTypeAscription",
    boxed
)]
pub fn is_type_ascription(stx: Syntax) -> bool {
    stx_is_of_kind(&stx, K_TYPE_ASCRIPTION.get())
}

/// `blockImplicitLambda stx`: implicit lambdas are not introduced for `@f`, `@f a ...`, `fun`
/// with implicit binders, holes, tactic blocks, `no_implicit_lambda%` and type ascriptions
/// (parentheses dropped first).
#[lean_obj::lean_export("Lean.Elab.Term.blockImplicitLambda", boxed)]
pub fn block_implicit_lambda(stx: Syntax) -> bool {
    let stx = crate::grammar::command_hand::drop_parens(stx);
    is_explicit(stx.clone())
        || is_explicit_app(stx.clone())
        || is_lambda_with_implicit(stx.clone())
        || is_hole(stx.clone())
        || is_tactic_block(stx.clone())
        || is_no_implicit_lambda(stx.clone())
        || is_type_ascription(stx)
}

/// `ensureHasType expectedType? e errorMsgHeader? f?`: `e`, coerced to the expected type when its
/// type is not definitionally equal to it.
#[lean_obj::lean_export("Lean.Elab.Term.ensureHasType", boxed)]
pub fn ensure_has_type(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
    e: Expr,
    error_msg_header_q: LOption<LString>,
    f_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::OptionApi;
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return Ok(e);
    };
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
    if crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), ty, expected_type.clone())? {
        return Ok(e);
    }
    crate::elab::term::term_elab_m::mk_coe(
        m,
        expected_type,
        e,
        f_q,
        error_msg_header_q,
        LOption::none(),
        LOption::none(),
    )
}

static ELAB_IMPLICIT_FORALL: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "implicitForall"]));

/// `withFreshMacroScope x` in `TermElabM` (`Core.withFreshMacroScope`): `x` under a fresh macro
/// scope taken from the core state's counter.
pub(crate) fn with_fresh_macro_scope_r<R>(
    m: &mut TermM<'_>,
    f: impl FnOnce(&mut TermM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::{ColdApi as _, StateApi as _};
    let st = m.inner().inner().with_state(|s| s.clone());
    let fresh = st.next_macro_scope().clone();
    m.inner_mut()
        .inner_mut()
        .state()
        .set(st.with_next_macro_scope(fresh.add(&lean_obj::Nat::from_u64(1))));
    let core_ctx = m.inner().inner().ctx().clone();
    let cold = core_ctx.to_cold().clone().with_curr_macro_scope(fresh);
    let core_ctx = core_ctx.with_to_cold(cold);
    m.with_inner(
        |meta| meta.map_inner(|core| core.rebind(&core_ctx)),
        |m| f(m),
    )
}

/// `elabImplicitLambdaAux stx catchExPostpone expectedType impFVars`: the body elaborated against
/// the expected type, abstracted over the implicit variables (errors mention them).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabImplicitLambdaAux",
    boxed
)]
pub fn elab_implicit_lambda_aux(
    m: &mut TermM<'_>,
    stx: Syntax,
    catch_ex_postpone: bool,
    expected_type: Expr,
    imp_fvars: &LArray<Expr>,
) -> TermResult<Expr> {
    let body = elab_using_elab_fns(
        m,
        stx,
        LOption::some(expected_type.clone()),
        catch_ex_postpone,
    )?;
    let r = (|| -> TermResult<Expr> {
        let body = ensure_has_type(
            m,
            LOption::some(expected_type),
            body,
            LOption::none(),
            LOption::none(),
        )?;
        let r = crate::meta::binding::exports::mk_lambda_fvars(
            m.inner_mut(),
            imp_fvars,
            body,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        let r2 = r.clone();
        crate::core::rt::trace::trace(m, ELAB_IMPLICIT_FORALL.get(), move || {
            crate::data::vocab::message_format::of_expr_port(r2)
        })?;
        Ok(r)
    })();
    match r {
        Ok(r) => Ok(r),
        Err(ex)
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone()) =>
        {
            Err(ex)
        }
        Err(ex) => Err(
            crate::elab::term::term_elab_m::decorate_error_message_with_lambda_implicit_vars(
                m, ex, imp_fvars,
            )?,
        ),
    }
}

/// `elabImplicitLambda stx catchExPostpone type`: implicit lambdas introduced for the type's
/// leading implicit binders, then the body (`elabImplicitLambdaAux`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabImplicitLambda",
    boxed
)]
pub fn elab_implicit_lambda(
    m: &mut TermM<'_>,
    stx: Syntax,
    catch_ex_postpone: bool,
    ty: Expr,
) -> TermResult<Expr> {
    elab_implicit_lambda_loop(m, stx, catch_ex_postpone, ty, LArray::new())
}

/// `elabImplicitLambda.loop stx catchExPostpone type fvars`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabImplicitLambda.loop",
    boxed
)]
pub fn elab_implicit_lambda_loop(
    m: &mut TermM<'_>,
    stx: Syntax,
    catch_ex_postpone: bool,
    ty: Expr,
    fvars: LArray<Expr>,
) -> TermResult<Expr> {
    use lean_types::lean::core_m::ColdApi as _;
    use lean_types::lean::expr::BinderInfo;
    let w = crate::meta::meta_basic::exports::whnf_forall(m.inner_mut(), ty.clone())?;
    let ExprView::ForallE {
        binder_name: n,
        binder_type: d,
        body: b,
        binder_info: c,
    } = w.view()
    else {
        return elab_implicit_lambda_aux(m, stx, catch_ex_postpone, ty, &fvars);
    };
    if c == BinderInfo::Default {
        return elab_implicit_lambda_aux(m, stx, catch_ex_postpone, ty, &fvars);
    }
    let (n, d, b) = (n.clone(), d.clone(), b.clone());
    with_fresh_macro_scope_r(m, move |m| {
        let core_ctx = m.inner().inner().ctx().clone();
        let n = slean_init::core_data::init::prelude::add_macro_scope(
            core_ctx.to_cold().quot_context().clone(),
            n,
            core_ctx.to_cold().curr_macro_scope().clone(),
        );
        let caps = vec![
            b.clone().into_obj(),
            stx.clone().into_obj(),
            fvars.clone().into_obj(),
        ];
        let k = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            caps,
            1,
            move |m, caps, args| {
                let fvar = Expr::from_obj(args[0].clone());
                let ty = slean_leanobj::instantiate::instantiate1(Expr::cast_ref(&caps[0]), &fvar);
                elab_implicit_lambda_loop(
                    m,
                    Syntax::from_obj(caps[1].clone()),
                    catch_ex_postpone,
                    ty,
                    LArray::<Expr>::from_obj(caps[2].clone()).push(fvar),
                )
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
            },
        );
        let r = with_local_decl(
            m,
            n,
            c as u8,
            d,
            k.into_obj(),
            lean_types::lean::local_context::LocalDeclKind::Default as u8,
        )?;
        Ok(Expr::from_obj(r))
    })
}

/// `Term.saveState`: the `MetaM` saved state and the term state.
#[lean_obj::lean_export("Lean.Elab.Term.saveState", boxed, red_arg(x1 borrowed, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn save_state(
    m: &mut TermM<'_>,
) -> TermResult<lean_types::lean::elab::term::term_elab_m::TermSavedState> {
    use lean_types::lean::elab::term::term_elab_m::{TermSavedState, TermSavedStateApi};
    let meta = crate::meta::basic_state::exports::save_state(m.inner_mut())?;
    let elab = m.with_state(|s| s.clone());
    Ok(TermSavedState::mk(meta, elab))
}

/// `Term.SavedState.restore s restoreInfo`: the saved state back, except for the trace messages
/// and (unless `restoreInfo`) the info trees, which are never backtracked.
#[lean_obj::lean_export("Lean.Elab.Term.SavedState.restore", boxed)]
pub fn saved_state_restore(
    m: &mut TermM<'_>,
    s: lean_types::lean::elab::term::term_elab_m::TermSavedState,
    restore_info: bool,
) -> TermResult<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::term::term_elab_m::TermSavedStateApi;
    let (trace_state, info_state) = m
        .inner()
        .inner()
        .with_state(|st| (st.trace_state().clone(), st.info_state().clone()));
    crate::meta::basic_state::exports::saved_state_restore(m.inner_mut(), s.meta().clone())?;
    m.state().set(s.elab().clone());
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|st| st.with_trace_state(trace_state));
    if !restore_info {
        m.inner_mut()
            .inner_mut()
            .state()
            .update(|st| st.with_info_state(info_state));
    }
    Ok(())
}

static LEAN_SYNTH_INSTANCE_FAILED: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["lean", "synthInstanceFailed"]));

/// `synthesizeInstMVarCore instMVar maxResultSize? extraErrorMsg?`: the instance metavariable
/// solved by type class resolution: `true` when solved (or consistent with its assignment),
/// `false` to try again later, an error when resolution or assignment irrevocably fails.
#[lean_obj::lean_export("Lean.Elab.Term.synthesizeInstMVarCore", boxed)]
pub fn synthesize_inst_mvar_core(
    m: &mut TermM<'_>,
    inst_mvar: MVarId,
    max_result_size_q: LOption<lean_obj::Nat>,
    extra_error_msg_q: &LOption<MessageData>,
) -> TermResult<bool> {
    use lean_types::lean::data::l_option::LOptionView;
    use lean_types::lean::message::MessageDataApi as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let extra_error_msg = crate::elab::term::term_elab_m::extra_msg_to_msg(extra_error_msg_q);
    let decl = get_mvar_decl(m, inst_mvar.clone())?;
    let ty = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, decl.r#type().clone())?;
    let result = crate::meta::synth_instance::exports::try_synth_instance(
        m.inner_mut(),
        ty.clone(),
        max_result_size_q,
    )?;
    let throw = |m: &mut TermM<'_>, msg: MessageData| -> TermResult<bool> {
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    match result.view() {
        LOptionView::Some { a0: val } => {
            let val = val.clone();
            let mvar = Expr::mvar(inst_mvar.clone());
            if crate::elab::term::term_elab_m::mvar_id_is_assigned_typed(m, &inst_mvar)? {
                let old_val = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, mvar)?;
                if !crate::meta::meta_basic::exports::is_expr_def_eq(
                    m.inner_mut(),
                    old_val.clone(),
                    val.clone(),
                )? {
                    if crate::elab::term::term_elab_m::contains_pending_mvar(
                        m.inner_mut(),
                        old_val.clone(),
                    )? || crate::elab::term::term_elab_m::contains_pending_mvar(
                        m.inner_mut(),
                        val.clone(),
                    )? {
                        return Ok(false);
                    }
                    use lean_types::ProdApi;
                    let old_val_type = crate::meta::infer_type::exports::infer_type_imp(
                        m.inner_mut(),
                        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(old_val.clone())),
                    )?;
                    let val_type = crate::meta::infer_type::exports::infer_type_imp(
                        m.inner_mut(),
                        val.clone(),
                    )?;
                    if !crate::meta::meta_basic::exports::is_expr_def_eq(
                        m.inner_mut(),
                        old_val_type.clone(),
                        val_type.clone(),
                    )? {
                        let r = crate::meta::check::exports::add_pp_explicit_to_expose_diff(
                            m.inner_mut(),
                            old_val_type,
                            val_type,
                        )?;
                        let (old_val_type, val_type) = (r.fst().clone(), r.snd().clone());
                        let parts = [
                            text(
                                "synthesized type class instance type is not definitionally equal to expected type, synthesized",
                            ),
                            crate::data::vocab::message_format::indent_expr_port(val),
                            text("\nhas type"),
                            crate::data::vocab::message_format::indent_expr_port(val_type),
                            text("\nexpected"),
                            crate::data::vocab::message_format::indent_expr_port(old_val_type),
                            extra_error_msg,
                        ];
                        return throw(
                            m,
                            parts
                                .into_iter()
                                .reduce(MessageData::compose)
                                .expect("nonempty"),
                        );
                    }
                    let r = crate::meta::check::exports::add_pp_explicit_to_expose_diff(
                        m.inner_mut(),
                        old_val,
                        val,
                    )?;
                    let (old_val, val) = (r.fst().clone(), r.snd().clone());
                    let parts = [
                        text(
                            "synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized",
                        ),
                        crate::data::vocab::message_format::indent_expr_port(val),
                        text("\ninferred"),
                        crate::data::vocab::message_format::indent_expr_port(old_val),
                        extra_error_msg,
                    ];
                    return throw(
                        m,
                        parts
                            .into_iter()
                            .reduce(MessageData::compose)
                            .expect("nonempty"),
                    );
                }
            } else if !crate::meta::meta_basic::exports::is_expr_def_eq(
                m.inner_mut(),
                mvar,
                val.clone(),
            )? {
                let parts = [
                    text("failed to assign synthesized type class instance"),
                    crate::data::vocab::message_format::indent_expr_port(val),
                    extra_error_msg,
                ];
                return throw(
                    m,
                    parts
                        .into_iter()
                        .reduce(MessageData::compose)
                        .expect("nonempty"),
                );
            }
            Ok(true)
        }
        LOptionView::Undef => Ok(false),
        LOptionView::None => {
            if m.ctx().ignore_tc_failures() {
                return Ok(false);
            }
            let use_trace = crate::lean_globals::lean::elab::term::term_elab_m::USE_TRACE_SYNTH_MSG
                .get()
                .clone();
            let msg = match ty.view() {
                ExprView::App { r#fn, arg } => match (r#fn.view(), arg.view()) {
                    (
                        ExprView::Const { decl_name: cls, .. },
                        ExprView::Const { decl_name: typ, .. },
                    ) => {
                        let env = crate::core::rt::core_m::CoreOps::env(m.inner().inner());
                        if crate::elab::term::term_elab_m::derivable(Some(&env), cls)
                            .unwrap_or(false)
                        {
                            let hint = [
                                text("Adding the command `deriving instance "),
                                crate::data::vocab::message::message_of_name(cls.clone()),
                                text(" for "),
                                crate::data::vocab::message::message_of_name(typ.clone()),
                                text("` may allow Lean to derive the missing instance."),
                            ]
                            .into_iter()
                            .reduce(MessageData::compose)
                            .expect("nonempty");
                            MessageData::compose(
                                extra_error_msg,
                                crate::data::vocab::message::message_hint_prime(hint),
                            )
                        } else {
                            MessageData::compose(extra_error_msg, use_trace)
                        }
                    }
                    _ => MessageData::compose(extra_error_msg, use_trace),
                },
                _ => MessageData::compose(extra_error_msg, use_trace),
            };
            let parts = [
                text("failed to synthesize instance of type class"),
                crate::data::vocab::message_format::indent_expr_port(ty),
                msg,
            ];
            return throw_named_error(
                m,
                LEAN_SYNTH_INSTANCE_FAILED.get().clone(),
                parts
                    .into_iter()
                    .reduce(MessageData::compose)
                    .expect("nonempty"),
            );
        }
        _ => unreachable!("LOption has three constructors"),
    }
}

/// `exprToSyntax e`: a fresh `?m` hole (under a fresh macro scope) elaborated against `e`'s type
/// and assigned `e`.
#[lean_obj::lean_export("Lean.Elab.Term.exprToSyntax", boxed)]
pub fn expr_to_syntax(m: &mut TermM<'_>, e: Expr) -> TermResult<Syntax> {
    use lean_types::init::prelude::{PosRaw, PosRawApi, SubstringRaw, SubstringRawApi, SyntaxApi};
    with_fresh_macro_scope_r(m, move |m| {
        let core_ctx = m.inner().inner().ctx().clone();
        let info =
            slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
        let atom = Syntax::atom(info.clone(), LString::new("?"));
        let raw = SubstringRaw::mk(
            LString::new("m"),
            PosRaw::mk(lean_obj::Nat::small(0)),
            PosRaw::mk(lean_obj::Nat::small(1)),
        );
        let val = slean_init::core_data::init::prelude::add_macro_scope(
            core_ctx.to_cold().quot_context().clone(),
            crate::elab::options::name_of(&["m"]),
            core_ctx.to_cold().curr_macro_scope().clone(),
        );
        let ident = Syntax::ident(info.clone(), raw, val, List::from_vec(vec![]));
        let result = slean_init::core_data::init::prelude::syntax_node2(
            info,
            K_SYNTHETIC_HOLE.get().clone(),
            atom,
            ident,
        );
        let e_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
        let mvar = elab_term(m, result.clone(), LOption::some(e_type), true, true)?;
        crate::elab::builtin_term::mvar_id_assign_spec(
            m,
            crate::data::vocab::expr::mvar_id_bang(&mvar),
            e,
        )?;
        Ok(result)
    })
}

// ---------------------------------------------------------------------------------------------
// Coercions with custom errors, auto-bound implicits, postponement and small helpers.

/// `mkCoeWithErrorMsgs expectedType e mkImmedErrorMsg mkErrorMsg`: `mkCoe` with custom errors.
#[lean_obj::lean_export("Lean.Elab.Term.mkCoeWithErrorMsgs", boxed)]
pub fn mk_coe_with_error_msgs(
    m: &mut TermM<'_>,
    expected_type: Expr,
    e: Expr,
    mk_immed_error_msg: Obj,
    mk_error_msg: Obj,
) -> TermResult<Expr> {
    crate::elab::term::term_elab_m::mk_coe(
        m,
        expected_type,
        e,
        LOption::none(),
        LOption::none(),
        LOption::some(mk_error_msg),
        LOption::some(mk_immed_error_msg),
    )
}

/// `ensureHasTypeWithErrorMsgs expectedType? e mkImmedErrorMsg mkErrorMsg`: `ensureHasType` with
/// custom errors.
#[lean_obj::lean_export("Lean.Elab.Term.ensureHasTypeWithErrorMsgs", boxed)]
pub fn ensure_has_type_with_error_msgs(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
    e: Expr,
    mk_immed_error_msg: Obj,
    mk_error_msg: Obj,
) -> TermResult<Expr> {
    use lean_types::OptionApi;
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return Ok(e);
    };
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
    if crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), ty, expected_type.clone())? {
        return Ok(e);
    }
    mk_coe_with_error_msgs(m, expected_type, e, mk_immed_error_msg, mk_error_msg)
}

/// `decorateErrorMessageWithLambdaImplicitVars ex impFVars`: an error message extended with the
/// variables the implicit lambda feature introduced.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.decorateErrorMessageWithLambdaImplicitVars",
    boxed
)]
pub fn decorate_error_message_with_lambda_implicit_vars(
    m: &mut TermM<'_>,
    ex: Exception,
    imp_fvars: &LArray<Expr>,
) -> TermResult<Exception> {
    use lean_types::lean::exception::{ExceptionApi, ExceptionView};
    let ExceptionView::Error { r#ref, msg } = ex.view() else {
        return Ok(ex);
    };
    let (r, msg) = (r#ref.clone(), msg.clone());
    if imp_fvars.is_empty() {
        return Ok(Exception::error(r, msg));
    }
    let mut msg = MessageData::compose(
        msg,
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "\nthe following variables have been introduced by the implicit lambda feature",
        )),
    );
    for fvar in imp_fvars.iter() {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), fvar.clone())?;
        let aux = MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::of_expr_port(fvar.clone()),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    " : ",
                )),
            ),
            crate::data::vocab::message_format::of_expr_port(ty),
        );
        let aux = add_message_context_full(m.inner_mut(), aux);
        msg = MessageData::compose(msg, crate::data::vocab::message::indent_d(aux));
    }
    let msg = MessageData::compose(
        msg,
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "\nyou can disable implicit lambdas using `@` or writing a lambda expression with `{}` or `[]` binder annotations.",
        )),
    );
    Ok(Exception::error(r, msg))
}

/// `getFVarLocalDecl! fvar`: the free variable's local declaration.
#[lean_obj::lean_export("Lean.Elab.Term.getFVarLocalDecl!", boxed)]
pub fn get_fvar_local_decl_bang(
    m: &mut TermM<'_>,
    fvar: &Expr,
) -> TermResult<lean_types::lean::local_context::LocalDecl> {
    use lean_types::OptionApi;
    use lean_types::lean::meta::basic::ContextApi as _;
    let lctx = m.inner().ctx().lctx().clone();
    match crate::data::vocab::local_context::find_q(
        lctx,
        crate::data::vocab::expr::fvar_id_bang(fvar),
    )
    .get()
    {
        Some(d) => Ok(d.clone()),
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Elab.Term.TermElabM"),
                &LString::new("Lean.Elab.Term.getFVarLocalDecl!"),
                lean_obj::Nat::from_u64(625),
                lean_obj::Nat::from_u64(14),
                &LString::new("unreachable code has been reached"),
            );
            term_panic(msg)
        }
    }
}

/// `mkAuxName suffix`: an auxiliary declaration name of kind `suffix`.
#[lean_obj::lean_export("Lean.Elab.Term.mkAuxName", boxed)]
pub fn mk_aux_name(m: &mut TermM<'_>, suffix: Name) -> TermResult<Name> {
    // mkAuxDeclName (kind := suffix): a unique name from Core's declaration name generator.
    use lean_types::ProdApi as _;
    use lean_types::lean::core_m::StateApi as _;
    let (env, ngen) = m
        .inner()
        .inner()
        .with_state(|s| (s.env().clone(), s.aux_decl_n_gen().clone()));
    let r = crate::env::core_m_ops::mk_unique_name(env, ngen, suffix);
    let ngen = r.snd().clone();
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(ngen));
    Ok(r.fst().clone())
}

static ELAB_POSTPONE: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "postpone"]));
static ELAB_LETREC: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "letrec"]));

/// `postponeElabTermCore stx expectedType?`: a synthetic opaque metavariable standing for the
/// postponed elaboration of `stx` (resumed later in the saved context).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.postponeElabTermCore",
    boxed
)]
pub fn postpone_elab_term_core(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::OptionApi;
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarKind, SyntheticMVarKindApi};
    let (stx2, et2) = (stx.clone(), expected_type_q.clone());
    crate::core::rt::trace::trace(m, ELAB_POSTPONE.get(), move || {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let et = match et2.get() {
            Some(e) => crate::data::vocab::message_format::of_expr_port(e.clone()),
            None => crate::data::vocab::message::message_of_format(Format::text(LString::new(
                "<not-available>",
            ))),
        };
        MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::of_syntax(stx2),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    " : ",
                )),
            ),
            et,
        )
    })?;
    let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        expected_type_q,
        lean_types::lean::metavar_context::MetavarKind::from_repr(2),
        Name::anonymous(),
    )?;
    let ctx = save_context(m)?;
    crate::elab::term::term_elab_m::register_synthetic_mvar(
        m,
        stx,
        crate::data::vocab::expr::mvar_id_bang(&mvar),
        SyntheticMVarKind::postponed(ctx),
    )?;
    Ok(mvar)
}

/// `traceAtCmdPos cls msg`: a trace message at the command's position.
#[lean_obj::lean_export("Lean.Elab.Term.traceAtCmdPos", boxed)]
pub fn trace_at_cmd_pos(m: &mut TermM<'_>, cls: Name, msg: Obj) -> TermResult<()> {
    let missing = Syntax::missing();
    with_ref(m, &missing, move |m| {
        crate::core::rt::trace::trace(m, &cls, move || {
            MessageData::from_obj(Closure::cast_ref(&msg).apply1(lean_obj::Obj::boxed(0)))
        })
    })
}

/// `isLetRecAuxMVar mvarId`: whether `mvarId` (up to delayed assignments) stands for a `let rec`
/// being lifted.
#[lean_obj::lean_export("Lean.Elab.Term.isLetRecAuxMVar", boxed)]
pub fn is_let_rec_aux_mvar(m: &mut TermM<'_>, mvar_id: MVarId) -> TermResult<bool> {
    use lean_types::lean::elab::term::term_elab_m::{LetRecToLiftApi, TermStateApi as _};
    let lifts = m.with_state(|s| s.let_recs_to_lift().clone());
    let (mv, lifts2) = (mvar_id.clone(), lifts.clone());
    crate::core::rt::trace::trace(m, ELAB_LETREC.get(), move || {
        let items: Vec<MessageData> = lifts2
            .iter()
            .map(|t| {
                crate::data::vocab::message_format::of_expr_port(Expr::mvar(t.mvar_id().clone()))
            })
            .collect();
        let parts = [
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "mvarId: ",
            )),
            crate::data::vocab::message_format::of_expr_port(Expr::mvar(mv)),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                " letrecMVars: ",
            )),
            crate::data::vocab::message::message_of_list(List::from_vec(items)),
        ];
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty")
    })?;
    let root = get_delayed_mvar_root(m, mvar_id);
    let root2 = root.clone();
    crate::core::rt::trace::trace(m, ELAB_LETREC.get(), move || {
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "mvarId root: ",
            )),
            crate::data::vocab::message_format::of_expr_port(Expr::mvar(root2)),
        )
    })?;
    let lifts = m.with_state(|s| s.let_recs_to_lift().clone());
    Ok(lifts.iter().any(|t| t.mvar_id() == &root))
}

/// `addAutoBoundImplicits xs inlayHintPos?`: the auto-bound implicits (each preceded by the
/// unassigned metavariables of its type) followed by `xs`; an error when one depends on an
/// explicitly provided argument.
#[lean_obj::lean_export("Lean.Elab.Term.addAutoBoundImplicits", boxed)]
pub fn add_auto_bound_implicits(
    m: &mut TermM<'_>,
    xs: &LArray<Expr>,
    inlay_hint_pos_q: LOption<lean_types::init::prelude::PosRaw>,
) -> TermResult<LArray<Expr>> {
    use lean_types::OptionApi;
    let autos: LArray<Expr> = match m.ctx().auto_bound_implicit_context().get() {
        Some(c) => ::lean_obj::retype(crate::data::data::persistent_array::to_array(
            &lean_types::lean::data::persistent_array::PersistentArray::<Expr>::from_obj(
                c.bound_variables().clone(),
            ),
        )),
        None => LArray::new(),
    };
    add_auto_bound_implicits_go(
        m,
        xs,
        inlay_hint_pos_q,
        List::from_vec(autos.iter().cloned().collect()),
        LArray::new(),
    )
}

/// `addAutoBoundImplicits.go xs inlayHintPos? todo autos`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.addAutoBoundImplicits.go",
    boxed
)]
pub fn add_auto_bound_implicits_go(
    m: &mut TermM<'_>,
    xs: &LArray<Expr>,
    inlay_hint_pos_q: LOption<lean_types::init::prelude::PosRaw>,
    todo: List<Expr>,
    autos: LArray<Expr>,
) -> TermResult<LArray<Expr>> {
    use lean_types::OptionApi;
    let mut autos = autos;
    for auto in todo.iter() {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), auto.clone())?;
        let except = Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)).into_obj();
        autos = crate::elab::term::term_elab_m::collect_unassigned_mvars(m, ty, autos, except)?;
        autos = autos.push(auto.clone());
    }
    if let Some(pos) = inlay_hint_pos_q.get() {
        crate::elab::term::term_elab_m::add_auto_bound_implicits_inlay_hint(
            m,
            &autos,
            pos.clone(),
        )?;
    }
    for auto in autos.iter() {
        if !crate::data::vocab::expr::is_fvar(auto) {
            continue;
        }
        let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
            m.inner_mut(),
            crate::data::vocab::expr::fvar_id_bang(auto),
        )?;
        for x in xs.iter() {
            if local_decl_depends_on(
                m,
                decl.clone(),
                crate::data::vocab::expr::fvar_id_bang(x),
                true,
            )? {
                let parts = [
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "invalid auto implicit argument `",
                    )),
                    crate::data::vocab::message_format::of_expr_port(auto.clone()),
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "`, it depends on explicitly provided argument `",
                    )),
                    crate::data::vocab::message_format::of_expr_port(x.clone()),
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "`",
                    )),
                ];
                return crate::core::rt::monad_env::throw_error(
                    m,
                    parts
                        .into_iter()
                        .reduce(MessageData::compose)
                        .expect("nonempty"),
                );
            }
        }
    }
    let mut out = autos;
    for x in xs.iter() {
        out = out.push(x.clone());
    }
    Ok(out)
}

/// The level metavariables of `e` (`collectLevelMVars {} e |>.result`, as a set).
fn level_mvars_of(
    e: &Expr,
    out: &mut Vec<lean_types::lean::level::LevelMVarId>,
    seen: &mut std::collections::HashSet<Expr>,
) {
    fn level(
        l: &lean_types::lean::level::Level,
        out: &mut Vec<lean_types::lean::level::LevelMVarId>,
    ) {
        use lean_types::lean::level::LevelView;
        match l.view() {
            LevelView::Succ { a0 } => level(a0, out),
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                level(a0, out);
                level(a1, out);
            }
            LevelView::Mvar { a0 } => {
                if !out.contains(a0) {
                    out.push(a0.clone());
                }
            }
            _ => {}
        }
    }
    if !seen.insert(e.clone()) {
        return;
    }
    match e.view() {
        ExprView::Const { us, .. } => us.iter().for_each(|u| level(u, out)),
        ExprView::Sort { u } => level(u, out),
        ExprView::App { r#fn, arg } => {
            level_mvars_of(r#fn, out, seen);
            level_mvars_of(arg, out, seen);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            level_mvars_of(binder_type, out, seen);
            level_mvars_of(body, out, seen);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            level_mvars_of(r#type, out, seen);
            level_mvars_of(value, out, seen);
            level_mvars_of(body, out, seen);
        }
        ExprView::Mdata { expr, .. } => level_mvars_of(expr, out, seen),
        ExprView::Proj { r#struct, .. } => level_mvars_of(r#struct, out, seen),
        _ => {}
    }
}

/// `logUnassignedLevelMVarsUsingErrorInfos pendingLevelMVarIds`: the registered universe errors
/// mentioning a pending level metavariable logged (unless other errors were already logged);
/// whether any applied.
#[lean_obj::lean_export("Lean.Elab.Term.logUnassignedLevelMVarsUsingErrorInfos", boxed)]
pub fn log_unassigned_level_mvars_using_error_infos(
    m: &mut TermM<'_>,
    pending: &LArray<lean_types::lean::level::LevelMVarId>,
) -> TermResult<bool> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::term::term_elab_m::{LevelMVarErrorInfoApi, TermStateApi as _};
    if pending.is_empty() {
        return Ok(false);
    }
    let has_other_errors = m
        .inner()
        .inner()
        .with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
    let mut has_new_errors = false;
    let mut errors = Vec::new();
    let infos = m.with_state(|s| s.level_m_var_error_infos().clone());
    for info in infos.iter() {
        let e = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, info.expr().clone())?;
        let mut lmvars = Vec::new();
        level_mvars_of(&e, &mut lmvars, &mut std::collections::HashSet::new());
        if lmvars.iter().any(|l| pending.iter().any(|p| p == l)) {
            if !has_other_errors {
                errors.push(info.clone());
            }
            has_new_errors = true;
        }
    }
    for error in errors {
        level_mvar_error_info_log_error(m, error)?;
    }
    Ok(has_new_errors)
}

/// `withoutModifyingElabMetaStateWithInfo x`: `x` with its info trees saved in context, the term
/// and `MetaM` states put back afterwards (also on error).
#[lean_obj::lean_export("Lean.Elab.Term.withoutModifyingElabMetaStateWithInfo", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_modifying_elab_meta_state_with_info(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    let s = m.with_state(|s| s.clone());
    let s_meta = m.inner().with_state(|s| s.clone());
    let r = crate::elab::info_tree::main::with_save_info_context_meta(
        m,
        |t| t.inner_mut(),
        |m| run(m, &x),
    );
    m.state().set(s);
    m.inner_mut().state().set(s_meta);
    r
}

/// `withoutModifyingStateWithInfoAndMessagesImpl x`: `x` with its state changes discarded except
/// for the info trees and messages.
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.withoutModifyingStateWithInfoAndMessagesImpl", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_modifying_state_with_info_and_messages_impl(
    m: &mut TermM<'_>,
    x: Obj,
) -> TermResult<Obj> {
    use lean_types::lean::core_m::{SavedStateApi as CoreSavedStateApi, StateApi as _};
    use lean_types::lean::elab::term::term_elab_m::TermSavedStateApi;
    use lean_types::lean::meta::basic::SavedStateApi as MetaSavedStateApi;
    let saved = save_state(m)?;
    let r = crate::elab::info_tree::main::with_save_info_context_meta(
        m,
        |t| t.inner_mut(),
        |m| run(m, &x),
    );
    let (info_state, messages) = m
        .inner()
        .inner()
        .with_state(|s| (s.info_state().clone(), s.messages().clone()));
    let meta = saved.meta().clone();
    let core = meta.core().clone();
    let st = core
        .to_state()
        .clone()
        .with_info_state(info_state)
        .with_messages(messages);
    let saved = saved.with_meta(meta.with_core(core.with_to_state(st)));
    saved_state_restore(m, saved, false)?;
    r
}

/// `adaptExpander exp`: the term elaborator expanding `stx` with `exp` first.
#[lean_obj::lean_export("Lean.Elab.Term.adaptExpander", boxed)]
pub fn adapt_expander(
    m: &mut TermM<'_>,
    exp: Obj,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    let stx2 = Syntax::from_obj(
        Closure::cast_ref(&exp)
            .call(m, vec![stx.clone().into_obj()])
            .map_err(Exception::from_obj)?,
    );
    let k = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![stx2.clone().into_obj(), expected_type_q.into_obj()],
        0,
        |m, caps, _args| {
            elab_term(
                m,
                Syntax::from_obj(caps[0].clone()),
                LOption::<Expr>::from_obj(caps[1].clone()),
                true,
                true,
            )
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    let r = with_macro_expansion(m, stx, stx2, k.into_obj())?;
    Ok(Expr::from_obj(r))
}

static AUTO_IMPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["autoImplicit"]));

/// `withAutoBoundImplicit k`: `k` with auto-bound implicits enabled (when the option allows):
/// an unbound identifier makes `k` start over with a new implicit local for it.
#[lean_obj::lean_export("Lean.Elab.Term.withAutoBoundImplicit", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn with_auto_bound_implicit(m: &mut TermM<'_>, k: Obj) -> TermResult<Obj> {
    use lean_types::lean::elab::auto_bound::{
        AutoBoundImplicitContext, AutoBoundImplicitContextApi,
    };
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let enabled = crate::elab::options::get_bool_option(&opts, AUTO_IMPLICIT.get(), true);
    let empty = crate::data::data::persistent_array::empty().into_obj();
    let init_ctx = AutoBoundImplicitContext::mk(enabled, empty);
    if enabled {
        let s = save_state(m)?;
        with_auto_bound_implicit_loop(m, k, s, init_ctx)
    } else {
        let ctx = m
            .ctx()
            .clone()
            .with_auto_bound_implicit_context(LOption::some(init_ctx));
        m.with_ctx(&ctx, |m| {
            Closure::cast_ref(&k)
                .call(m, vec![])
                .map_err(Exception::from_obj)
        })
    }
}

/// `withAutoBoundImplicit.loop k s ctx`.
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.withAutoBoundImplicit.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn with_auto_bound_implicit_loop(
    m: &mut TermM<'_>,
    k: Obj,
    s: lean_types::lean::elab::term::term_elab_m::TermSavedState,
    ctx: lean_types::lean::elab::auto_bound::AutoBoundImplicitContext,
) -> TermResult<Obj> {
    with_inc_rec_depth(m, move |m| {
        crate::env::core_m_ops::check_system(
            m.inner_mut().inner_mut(),
            LString::new("auto-implicit"),
        )?;
        let tctx = m
            .ctx()
            .clone()
            .with_auto_bound_implicit_context(LOption::some(ctx.clone()));
        let k2 = k.clone();
        let r = m.with_ctx(&tctx, |m| {
            // withSaveAutoImplicitInfoContext (its specialization in this loop)
            crate::elab::info_tree::main::with_saved_partial_info_context_with(
                m,
                |m| run(m, &k2),
                |m| {
                    use lean_types::OptionApi as _;
                    use lean_types::lean::elab::auto_bound::AutoBoundImplicitContextApi as _;
                    use lean_types::lean::elab::info_tree::types::{
                        PartialContextInfo, PartialContextInfoApi as _,
                    };
                    let implicits = match m.ctx().auto_bound_implicit_context().get() {
                        Some(c) => crate::data::data::persistent_array::to_array(
                            lean_obj::Value::cast_ref(c.bound_variables()),
                        ),
                        None => LArray::new(),
                    };
                    LOption::some(PartialContextInfo::auto_implicit_ctx(implicits))
                },
            )
        });
        match r {
            Ok(v) => Ok(v),
            Err(ex)
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone()) =>
            {
                Err(ex)
            }
            Err(ex) => {
                use lean_types::OptionApi;
                let Some(n) = crate::elab::exception::is_auto_bound_implicit_local_exception_q(&ex)
                    .get()
                    .cloned()
                else {
                    return Err(ex);
                };
                saved_state_restore(m, s.clone(), true)?;
                let ty = crate::meta::meta_basic::exports::mk_fresh_type_mvar(
                    m.inner_mut(),
                    lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                    Name::anonymous(),
                )?;
                let cont = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                    vec![k.clone(), ctx.clone().into_obj()],
                    1,
                    |m, caps, args| {
                        let x = Expr::from_obj(args[0].clone());
                        (|| -> TermResult<Obj> {
                            let s2 = save_state(m)?;
                            with_auto_bound_implicit_loop(
                                m,
                                caps[0].clone(),
                                s2,
                                crate::elab::auto_bound::push(Value::from_obj(caps[1].clone()), x),
                            )
                        })()
                        .map_err(|e| e.into_obj())
                    },
                );
                with_local_decl(
                    m,
                    n,
                    lean_types::lean::expr::BinderInfo::Implicit as u8,
                    ty,
                    cont.into_obj(),
                    lean_types::lean::local_context::LocalDeclKind::Default as u8,
                )
            }
        }
    })
}

/// `ContainsPendingMVar.visit e`: `false` (Lean's `failure`) when `e` reaches an unassigned,
/// undelayed metavariable through its subterms, local `let` values and delayed assignments.
fn contains_pending_mvar_visit(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &Expr,
    cache: &mut std::collections::HashSet<Expr>,
) -> core::result::Result<bool, Exception> {
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::local_context::LocalDeclView;
    use lean_types::lean::meta::basic::StateApi as _;
    if cache.contains(e) {
        return Ok(true);
    }
    let ok = match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            contains_pending_mvar_visit(m, binder_type, cache)?
                && contains_pending_mvar_visit(m, body, cache)?
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            contains_pending_mvar_visit(m, r#type, cache)?
                && contains_pending_mvar_visit(m, value, cache)?
                && contains_pending_mvar_visit(m, body, cache)?
        }
        ExprView::App { r#fn, arg } => {
            contains_pending_mvar_visit(m, r#fn, cache)?
                && contains_pending_mvar_visit(m, arg, cache)?
        }
        ExprView::Mdata { expr, .. } => contains_pending_mvar_visit(m, expr, cache)?,
        ExprView::Proj { r#struct, .. } => contains_pending_mvar_visit(m, r#struct, cache)?,
        ExprView::Fvar { fvar_id } => {
            let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id.clone())?;
            match decl.view() {
                LocalDeclView::Ldecl { value, .. } => {
                    let v = value.clone();
                    contains_pending_mvar_visit(m, &v, cache)?
                }
                _ => true,
            }
        }
        ExprView::Mvar { mvar_id } => {
            let e2 =
                ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(m, e.clone())?);
            if !slean_leanobj::expr_eq::expr_eqv(&e2, e) {
                contains_pending_mvar_visit(m, &e2, cache)?
            } else {
                let mctx = m.with_state(|s| s.mctx().clone());
                match crate::data::vocab::metavar_context::get_delayed_mvar_assignment_core_q(
                    &mctx, mvar_id,
                )
                .get()
                .cloned()
                {
                    Some(d) => {
                        use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
                        contains_pending_mvar_visit(
                            m,
                            &Expr::mvar(d.mvar_id_pending().clone()),
                            cache,
                        )?
                    }
                    None => false,
                }
            }
        }
        _ => true,
    };
    if ok {
        cache.insert(e.clone());
    }
    Ok(ok)
}

/// `containsPendingMVar e`: whether `e` contains a pending metavariable (also through local
/// `let` values).
#[lean_obj::lean_export("Lean.Elab.Term.containsPendingMVar", boxed)]
pub fn contains_pending_mvar(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> core::result::Result<bool, Exception> {
    let mut cache = std::collections::HashSet::new();
    Ok(!contains_pending_mvar_visit(m, &e, &mut cache)?)
}

/// `hasInfoHoleFor.go mvarId t`: whether the tree has a hole for `mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.hasInfoHoleFor.go",
    boxed
)]
pub fn has_info_hole_for_go(
    mvar_id: &MVarId,
    t: &lean_types::lean::elab::info_tree::types::InfoTree,
) -> bool {
    use lean_types::lean::elab::info_tree::types::InfoTreeView;
    match t.view() {
        InfoTreeView::Hole { mvar_id: m2 } => {
            slean_rt::containers::name::quick_cmp(
                Name::cast_ref(m2.as_obj()),
                Name::cast_ref(mvar_id.as_obj()),
            ) == std::cmp::Ordering::Equal
        }
        InfoTreeView::Context { t, .. } => has_info_hole_for_go(mvar_id, t),
        InfoTreeView::Node { children, .. } => {
            crate::data::data::persistent_array::to_array(children)
                .iter()
                .any(|c| has_info_hole_for_go(mvar_id, c))
        }
        _ => false,
    }
}

/// `hasInfoHoleFor mvarId`: whether the current info trees have a hole for `mvarId`.
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.hasInfoHoleFor", boxed, red_arg(x0 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn has_info_hole_for(m: &mut TermM<'_>, mvar_id: &MVarId) -> TermResult<bool> {
    use crate::elab::info_tree::main::InfoTreeM;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    let trees = m.get_info_state().trees().clone();
    Ok(crate::data::data::persistent_array::to_array(&trees)
        .iter()
        .any(|t| has_info_hole_for_go(mvar_id, t)))
}

/// `withDeclName name x`: `x` elaborating the declaration `name` (also its info context parent
/// and auxiliary-name prefix).
#[lean_obj::lean_export("Lean.Elab.Term.withDeclName", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_decl_name(m: &mut TermM<'_>, name: Name, x: Obj) -> TermResult<Obj> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let ctx = m
        .ctx()
        .clone()
        .with_decl_name_q(LOption::some(name.clone()));
    let inner = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![name.clone().into_obj(), x],
        0,
        |m, caps, _args| {
            with_decl_name_for_aux_naming(m, Name::from_obj(caps[0].clone()), &caps[1])
                .map_err(|e| e.into_obj())
        },
    );
    // withSaveParentDeclInfoContext (its specialization in withDeclName): the parent declaration is
    // the context's `declName?`.
    m.with_ctx(&ctx, |m| {
        crate::elab::info_tree::main::with_saved_partial_info_context_with(
            m,
            |m| run(m, &inner.into_obj()),
            |m| {
                use lean_types::OptionApi as _;
                use lean_types::lean::elab::info_tree::types::{
                    PartialContextInfo, PartialContextInfoApi as _,
                };
                match m.ctx().decl_name_q().get() {
                    Some(n) => LOption::some(PartialContextInfo::parent_decl_ctx(n.clone())),
                    None => LOption::none(),
                }
            },
        )
    })
}

/// The name `Lean.Elab.Term.BodyInfo` (the `TypeName` of `BodyInfo`).
static BODY_INFO_TYPE_NAME: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["Lean", "Elab", "Term", "BodyInfo"]));

/// `mkBodyInfo stx value?`: the custom info node carrying a definition body. (`BodyInfo` has one
/// field, so it is represented by `value?`; `Dynamic.mk` pairs it with its type name.)
#[lean_obj::lean_export("Lean.Elab.Term.mkBodyInfo")]
pub fn mk_body_info(
    stx: Syntax,
    value_q: LOption<Expr>,
) -> lean_types::lean::elab::info_tree::types::Info {
    use lean_types::ProdApi;
    use lean_types::lean::elab::info_tree::types::{CustomInfo, CustomInfoApi, Info, InfoApi};
    let dynamic = lean_types::Prod::new(BODY_INFO_TYPE_NAME.get().clone(), value_q);
    Info::of_custom_info(CustomInfo::mk(stx, dynamic.into_obj()))
}

/// `getBodyInfo? info`: the body carried by a `mkBodyInfo` node.
#[lean_obj::lean_export("Lean.Elab.Term.getBodyInfo?", boxed)]
pub fn get_body_info_q(
    info: &lean_types::lean::elab::info_tree::types::Info,
) -> LOption<LOption<Expr>> {
    use lean_types::ProdApi;
    use lean_types::lean::elab::info_tree::types::{CustomInfoApi, InfoView};
    match info.view() {
        InfoView::OfCustomInfo { i } => {
            let d = lean_types::Prod::<Name, LOption<Expr>>::cast_ref(i.value());
            if slean_rt::containers::name::quick_cmp(d.fst(), BODY_INFO_TYPE_NAME.get())
                == std::cmp::Ordering::Equal
            {
                LOption::some(d.snd().clone())
            } else {
                LOption::none()
            }
        }
        _ => LOption::none(),
    }
}

/// `addAutoBoundImplicits' xs type k inlayHintPos?`: `k` on `xs` extended with the auto-bound
/// implicits (re-telescoped when some of them are not free variables).
#[lean_obj::lean_export("Lean.Elab.Term.addAutoBoundImplicits'", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn add_auto_bound_implicits_prime(
    m: &mut TermM<'_>,
    xs: &LArray<Expr>,
    ty: Expr,
    k: Obj,
    inlay_hint_pos_q: LOption<lean_types::init::prelude::PosRaw>,
) -> TermResult<Obj> {
    let xs = add_auto_bound_implicits(m, xs, inlay_hint_pos_q)?;
    if xs.iter().all(|x| crate::data::vocab::expr::is_fvar(x)) {
        return lean_obj::closure::Closure::cast_ref(&k)
            .call(m, vec![xs.into_obj(), ty.into_obj()])
            .map_err(Exception::from_obj);
    }
    let n = xs.len() as u64;
    let e = crate::meta::binding::exports::mk_forall_fvars(
        m.inner_mut(),
        &xs,
        ty,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )?;
    forall_bounded_telescope(m, e, Some(n as usize), k, false, false)
}

/// The `MonadCacheT ExprStructEq Unit` cache of `forEachExprWithExposedLevelMVars.visit`: pointer
/// identity (the expressions are kept alive so their addresses stay unique).
#[derive(Default)]
struct ExposedLevelMVarsCache {
    seen: std::collections::HashSet<usize>,
    keep: Vec<Expr>,
}

/// `forEachExprWithExposedLevelMVars.visitLevel u e`: `f` on `e` (with level metavariables exposed)
/// when `u` has a level metavariable.
fn for_each_expr_with_exposed_level_mvars_visit_level(
    m: &mut TermM<'_>,
    u: &lean_types::lean::level::Level,
    e: &Expr,
    f: &Obj,
) -> TermResult<()> {
    if crate::data::vocab::level::has_mvar(u) {
        let e2 = crate::elab::term::term_elab_m::expose_level_mvars(m.inner_mut(), e.clone())?;
        lean_obj::closure::Closure::cast_ref(f)
            .call(m, vec![e2.into_obj()])
            .map_err(Exception::from_obj)?;
    }
    Ok(())
}

/// `forEachExprWithExposedLevelMVars.visit e head` with the enclosing expression `cur` (the reader).
fn for_each_expr_with_exposed_level_mvars_visit(
    m: &mut TermM<'_>,
    e: &Expr,
    head: bool,
    cur: &Expr,
    f: &Obj,
    cache: &std::rc::Rc<std::cell::RefCell<ExposedLevelMVarsCache>>,
) -> TermResult<()> {
    use lean_types::lean::expr::ExprView;
    if !crate::data::vocab::expr::has_level_mvar(e)
        || cache.borrow().seen.contains(&e.as_obj().addr())
    {
        return Ok(());
    }
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        }
        | ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            for_each_expr_with_exposed_level_mvars_visit(m, binder_type, false, e, f, cache)?;
            let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![body.clone().into_obj(), e.clone().into_obj(), f.clone()],
                1,
                |m, caps, args| {
                    let b = slean_leanobj::instantiate::instantiate1(
                        Expr::cast_ref(&caps[0]),
                        &Expr::from_obj(args[0].clone()),
                    );
                    let c2 = exposed_level_mvars_cache();
                    for_each_expr_with_exposed_level_mvars_visit(
                        m,
                        &b,
                        false,
                        Expr::cast_ref(&caps[1]),
                        &caps[2],
                        &c2,
                    )
                    .map(|()| Obj::boxed(0))
                    .map_err(|e| e.into_obj())
                },
            );
            with_local_decl(
                m,
                binder_name.clone(),
                binder_info as u8,
                binder_type.clone(),
                k.into_obj(),
                lean_types::lean::local_context::LocalDeclKind::Default as u8,
            )?;
        }
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            for_each_expr_with_exposed_level_mvars_visit(m, r#type, false, e, f, cache)?;
            for_each_expr_with_exposed_level_mvars_visit(m, value, false, e, f, cache)?;
            let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![body.clone().into_obj(), e.clone().into_obj(), f.clone()],
                1,
                |m, caps, args| {
                    let b = slean_leanobj::instantiate::instantiate1(
                        Expr::cast_ref(&caps[0]),
                        &Expr::from_obj(args[0].clone()),
                    );
                    let c2 = exposed_level_mvars_cache();
                    for_each_expr_with_exposed_level_mvars_visit(
                        m,
                        &b,
                        false,
                        Expr::cast_ref(&caps[1]),
                        &caps[2],
                        &c2,
                    )
                    .map(|()| Obj::boxed(0))
                    .map_err(|e| e.into_obj())
                },
            );
            crate::elab::binders::with_let_decl_typed(
                m,
                decl_name.clone(),
                r#type.clone(),
                value.clone(),
                k.into_obj(),
                nondep,
                lean_types::lean::local_context::LocalDeclKind::Default as u8,
            )?;
        }
        ExprView::Mdata { expr, .. } => {
            for_each_expr_with_exposed_level_mvars_visit(m, expr, false, e, f, cache)?
        }
        ExprView::Proj { r#struct, .. } => {
            for_each_expr_with_exposed_level_mvars_visit(m, r#struct, false, e, f, cache)?
        }
        ExprView::Sort { u } => for_each_expr_with_exposed_level_mvars_visit_level(m, u, cur, f)?,
        ExprView::Const { us, .. } => {
            let r = if head { cur } else { e };
            for u in us.iter() {
                for_each_expr_with_exposed_level_mvars_visit_level(m, u, r, f)?;
            }
        }
        ExprView::App { .. } => {
            let fun = crate::data::vocab::expr::get_app_fn(e);
            let args = crate::data::vocab::expr::get_app_args(e.clone());
            for_each_expr_with_exposed_level_mvars_visit(m, &fun, true, e, f, cache)?;
            for a in args.iter() {
                for_each_expr_with_exposed_level_mvars_visit(m, a, false, e, f, cache)?;
            }
        }
        _ => {}
    }
    let mut c = cache.borrow_mut();
    c.seen.insert(e.as_obj().addr());
    c.keep.push(e.clone());
    Ok(())
}

/// `forEachExprWithExposedLevelMVars e f`: `f` on each subterm (whole applications) of `e` with
/// level metavariables, those exposed for printing.
///
/// Lean's `visit e |>.run e |>.run {}` applies the trailing `{}` as the `TermElabM` context: the
/// visit (and every `f` call) runs under the default `Term.Context`, not the caller's. The compiled
/// code does the same, and its `_redArg` entry (the one callers use) is not even passed the
/// caller's context.
#[lean_obj::lean_export("Lean.Elab.Term.forEachExprWithExposedLevelMVars", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn for_each_expr_with_exposed_level_mvars(
    m: &mut TermM<'_>,
    e: Expr,
    f: Obj,
) -> TermResult<()> {
    let cache = std::rc::Rc::new(std::cell::RefCell::new(ExposedLevelMVarsCache::default()));
    let ctx = default_term_context();
    EXPOSED_LEVEL_MVARS_CACHES.with(|s| s.borrow_mut().push(cache.clone()));
    let r = m.with_ctx(&ctx, |m| {
        for_each_expr_with_exposed_level_mvars_visit(m, &e, false, &e, &f, &cache)
    });
    EXPOSED_LEVEL_MVARS_CACHES.with(|s| s.borrow_mut().pop());
    r
}

thread_local! {
    /// The caches of the `forEachExprWithExposedLevelMVars` traversals running on this thread,
    /// innermost last: the binder continuations (Lean closures, which hold no Rust state) find
    /// their traversal's cache here.
    static EXPOSED_LEVEL_MVARS_CACHES: std::cell::RefCell<Vec<std::rc::Rc<std::cell::RefCell<ExposedLevelMVarsCache>>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The cache of the innermost `forEachExprWithExposedLevelMVars` traversal on this thread.
fn exposed_level_mvars_cache() -> std::rc::Rc<std::cell::RefCell<ExposedLevelMVarsCache>> {
    EXPOSED_LEVEL_MVARS_CACHES.with(|s| {
        s.borrow()
            .last()
            .cloned()
            .expect("inside a forEachExprWithExposedLevelMVars traversal")
    })
}

/// The `Term.Context` built by `{}`: every field at its default.
pub fn default_term_context() -> lean_types::lean::elab::term::term_elab_m::Context {
    let never = lean_obj::closure::Closure::from_fn(1, |_args| Obj::boxed(0));
    // `{}` for a `NameMap`: the empty tree (`Std.DTreeMap.Internal.Impl.leaf`, a boxed scalar).
    let empty_map = || Obj::boxed(1);
    lean_types::lean::elab::term::term_elab_m::Context::mk(
        LOption::none(),
        lean_types::List::nil(),
        true,
        true,
        LOption::none(),
        never.into_obj(),
        empty_map(),
        empty_map(),
        true,
        true,
        false,
        false,
        false,
        false,
        LOption::none(),
        true,
        false,
        LArray::new(),
    )
}

/// The identifier a syntax quotation builds for `` `(c) `` with `c` the dotted name `parts`: the
/// raw text, the name under the current macro scope, and (for a global) the declaration it
/// resolved to when the quotation was elaborated.
pub fn quoted_ident(
    m: &TermM<'_>,
    info: lean_types::init::prelude::SourceInfo,
    parts: &[&str],
    preresolved_decl: bool,
) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxApi};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().inner().ctx().to_cold().clone();
    let n = crate::elab::options::name_of(parts);
    let raw = slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(
        &parts.join("."),
    ));
    let val = slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        n.clone(),
        cold.curr_macro_scope().clone(),
    );
    let pre = if preresolved_decl {
        lean_types::List::from_vec(vec![Preresolved::decl(
            n,
            lean_types::List::from_vec(vec![]),
        )])
    } else {
        lean_types::List::from_vec(vec![])
    };
    Syntax::ident(info, raw, val, pre)
}

/// `exposeLevelMVars e`: `e` with its level metavariables shown when printed (`pp.universes` on
/// constants and sorts, binder types shown), sorries left alone.
#[lean_obj::lean_export("Lean.Elab.Term.exposeLevelMVars", boxed)]
pub fn expose_level_mvars(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> core::result::Result<Expr, Exception> {
    use crate::meta::transform::Step;
    use lean_types::lean::expr::{ExprApi as _, ExprView};
    // `e.setOption optionName true`: `mkMData (MData.empty.set optionName true) e`.
    let set_option = |e: Expr, parts: &[&str]| {
        let empty =
            <lean_types::lean::data::kv_map::KVMap as lean_types::lean::data::kv_map::KVMapApi>::mk(
                List::nil(),
            );
        let data =
            crate::data::data::kv_map::set_bool(empty, crate::elab::options::name_of(parts), true);
        Expr::mdata(data, e)
    };
    let mut pre = |_: &mut lean_types::monad::CoreM<'_>, e: &Expr| {
        Ok(if crate::data::util::sorry::is_sorry(e) {
            Step::Done(e.clone())
        } else {
            Step::Continue(None)
        })
    };
    let mut post = |_: &mut lean_types::monad::CoreM<'_>, e: &Expr| {
        let e2 = match e.view() {
            ExprView::Const { us, .. } if us.iter().any(crate::data::vocab::level::has_mvar) => {
                crate::data::vocab::expr3::set_pp_universes(e.clone(), true)
            }
            ExprView::Sort { u } if crate::data::vocab::level::has_mvar(u) => {
                crate::data::vocab::expr3::set_pp_universes(e.clone(), true)
            }
            ExprView::Lam { binder_type, .. }
                if crate::data::vocab::expr::has_level_mvar(binder_type) =>
            {
                set_option(e.clone(), &["pp", "funBinderTypes"])
            }
            ExprView::LetE { r#type, .. } if crate::data::vocab::expr::has_level_mvar(r#type) => {
                set_option(e.clone(), &["pp", "letVarTypes"])
            }
            _ => e.clone(),
        };
        Ok(Step::Done(e2))
    };
    // `Core.transform` (its callbacks read nothing of `MetaM`).
    crate::meta::transform::core_transform(m.inner_mut(), &e, &mut pre, &mut post)
}

/// `getInfoTreeWithContext?`: the single info tree (holes substituted) wrapped in the current
/// command context.
#[lean_obj::lean_export("Lean.Elab.Term.getInfoTreeWithContext?", boxed, red_arg(x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn get_info_tree_with_context_q(
    m: &mut TermM<'_>,
) -> TermResult<LOption<lean_types::lean::elab::info_tree::types::InfoTree>> {
    use crate::elab::info_tree::main::InfoTreeM;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi, InfoStateApi, InfoTree, InfoTreeApi,
        PartialContextInfo, PartialContextInfoApi,
    };
    let st = m.get_info_state();
    let trees = crate::data::data::persistent_array::to_array(st.trees());
    if trees.len() > 1 {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Elab.Term.TermElabM"),
            &LString::new("Lean.Elab.Term.getInfoTreeWithContext?"),
            lean_obj::Nat::from_u64(790),
            lean_obj::Nat::from_u64(11),
            &LString::new("getInfoTreeWithContext: overfull tree"),
        );
        // `panic! …` at `Option InfoTree`: reported, then `default` (`none`).
        let none = LOption::<lean_types::lean::elab::info_tree::types::InfoTree>::none().into_obj();
        return Ok(lean_types::externs::init::prelude::panic_core::<
            LOption<lean_types::lean::elab::info_tree::types::InfoTree>,
        >(
            lean_types::init::prelude::Inhabited::cast_ref(&none), msg
        ));
    }
    let Some(t) = trees.iter().next().cloned() else {
        return Ok(LOption::none());
    };
    let t = crate::elab::info_tree::basic::substitute(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(t)),
        st.assignment(),
    );
    let cold = m.inner().inner().ctx().to_cold().clone();
    let (env, ngen) = m
        .inner()
        .inner()
        .with_state(|s| (s.env().clone(), s.ngen().clone()));
    let mctx = {
        use lean_types::init::prelude::InhabitedApi as _;
        crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
            .get()
            .default()
            .clone()
    };
    let cctx = CommandContextInfo::mk(
        env,
        LOption::none(),
        cold.file_map().clone(),
        mctx,
        cold.options().clone(),
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        ngen,
    );
    Ok(LOption::some(InfoTree::context(
        PartialContextInfo::command_ctx(cctx),
        t,
    )))
}

/// `mkCoe expectedType e f? errorMsgHeader? mkErrorMsg? mkImmedErrorMsg?`: `e` coerced to
/// `expectedType` (postponed as a synthetic metavariable while undetermined; a type mismatch
/// error when impossible).
#[lean_obj::lean_export("Lean.Elab.Term.mkCoe", boxed)]
pub fn mk_coe(
    m: &mut TermM<'_>,
    expected_type: Expr,
    e: Expr,
    f_q: LOption<Expr>,
    error_msg_header_q: LOption<LString>,
    mk_error_msg_q: LOption<Obj>,
    mk_immed_error_msg_q: LOption<Obj>,
) -> TermResult<Expr> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let (et, e1) = (expected_type.clone(), e.clone());
    let msg = move |m: &mut TermM<'_>, _r: &TermResult<Expr>| -> TermResult<MessageData> {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e1.clone())?;
        Ok([
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "adding coercion for ",
            )),
            crate::data::vocab::message_format::of_expr_port(e1.clone()),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(" : ")),
            crate::data::vocab::message_format::of_expr_port(ty),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(" =?= ")),
            crate::data::vocab::message_format::of_expr_port(et.clone()),
        ]
        .into_iter()
        .reduce(MessageData::compose)
        .expect("nonempty"))
    };
    let body = move |m: &mut TermM<'_>| -> TermResult<Expr> {
        let caps = vec![
            e.clone().into_obj(),
            expected_type.clone().into_obj(),
            f_q.clone().into_obj(),
            error_msg_header_q.clone().into_obj(),
            mk_error_msg_q.clone().into_obj(),
        ];
        let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            caps,
            0,
            |m, caps, _args| {
                let e2 = Expr::from_obj(caps[0].clone());
                let et2 = Expr::from_obj(caps[1].clone());
                let f2 = LOption::<Expr>::from_obj(caps[2].clone());
                let h2 = LOption::<LString>::from_obj(caps[3].clone());
                let mk2 = LOption::<Obj>::from_obj(caps[4].clone());
                (|| -> TermResult<Expr> {
                    use lean_types::ProdApi;
                    use lean_types::lean::data::l_option::LOptionView;
                    match crate::meta::coe::exports::coerce_collecting_names_q(
                        m.inner_mut(),
                        e2.clone(),
                        et2.clone(),
                    )?
                    .view()
                    {
                        LOptionView::Some { a0 } => {
                            use lean_types::lean::core_m::ContextApi as _;
                            use lean_types::lean::elab::info_tree::types::{
                                CustomInfo, CustomInfoApi, Info, InfoApi,
                            };
                            let r#ref = m.inner().inner().ctx().r#ref().clone();
                            // `Dynamic.mk (CoeExpansionTrace.mk names)`: the type name paired with the list.
                            let dynamic = lean_types::Prod::new(
                                crate::elab::options::name_of(&[
                                    "Lean",
                                    "Elab",
                                    "Term",
                                    "CoeExpansionTrace",
                                ]),
                                a0.snd().clone(),
                            );
                            crate::elab::info_tree::main::push_info_leaf(
                                m,
                                Info::of_custom_info(CustomInfo::mk(r#ref, dynamic.into_obj())),
                            );
                            Ok(a0.fst().clone())
                        }
                        LOptionView::None => {
                            return crate::core::rt::monad_env::throw_error(
                                m,
                                crate::data::vocab::message_format::string_to_message_data_port(
                                    LString::new("failed"),
                                ),
                            );
                        }
                        _ => {
                            use lean_types::lean::elab::term::term_elab_m::{
                                SyntheticMVarKind, SyntheticMVarKindApi,
                            };
                            let aux = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                                m.inner_mut(),
                                LOption::some(et2.clone()),
                                lean_types::lean::metavar_context::MetavarKind::from_repr(
                                    lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque
                                        as u8,
                                ),
                                <Name as lean_types::init::prelude::NameApi>::anonymous(),
                            )?;
                            let kind = SyntheticMVarKind::coe(
                                h2.clone(),
                                et2.clone(),
                                e2.clone(),
                                f2.clone(),
                                mk2.clone(),
                            );
                            crate::elab::term::term_elab_m::register_synthetic_mvar_with_curr_ref(
                                m,
                                crate::data::vocab::expr::mvar_id_bang(&aux),
                                kind,
                            )?;
                            Ok(aux)
                        }
                    }
                })()
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
            },
        );
        let r = without_macro_stack_at_err(m, x.into_obj());
        let header = |h: &LOption<LString>| match h.get() {
            Some(s) => LOption::some(crate::data::vocab::message::message_of_format(
                Format::text(s.clone()),
            )),
            None => LOption::none(),
        };
        match r {
            Ok(v) => Ok(Expr::from_obj(v)),
            Err(ex)
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone()) =>
            {
                Err(ex)
            }
            Err(ex) => {
                let msg_q = match ex.view() {
                    ExceptionView::Error { msg, .. } => LOption::some(msg.clone()),
                    _ => LOption::none(),
                };
                if let Some(mk) = mk_immed_error_msg_q.get().cloned() {
                    let r = lean_obj::closure::Closure::cast_ref(&mk)
                        .call(
                            m.inner_mut(),
                            vec![
                                msg_q.into_obj(),
                                expected_type.clone().into_obj(),
                                e.clone().into_obj(),
                            ],
                        )
                        .map_err(Exception::from_obj)?;
                    return crate::core::rt::monad_env::throw_error(m, MessageData::from_obj(r));
                }
                let ety =
                    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
                crate::elab::term::term_elab_m::throw_type_mismatch_error(
                    m.inner_mut(),
                    &header(&error_msg_header_q),
                    expected_type.clone(),
                    ety,
                    e.clone(),
                    f_q.clone(),
                    &msg_q,
                )?;
                unreachable!("throwTypeMismatchError returns no value")
            }
        }
    };
    crate::core::rt::trace::with_trace_node(
        m,
        &crate::elab::options::name_of(&["Elab", "coe"]),
        crate::core::rt::trace::default_trace_result,
        msg,
        body,
        true,
        "",
    )
}

/// `applyAttributesCore declName attrs applicationTime?` (private in Lean): each attribute applied
/// to `declName` (only those of the given application time, when one is given), with its info
/// node, trace node and logged errors.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.applyAttributesCore",
    boxed
)]
pub fn apply_attributes_core(
    m: &mut TermM<'_>,
    decl_name: Name,
    attrs: LArray<lean_types::lean::elab::attributes::Attribute>,
    application_time_q: LOption<
        lean_types::Boxed<lean_types::lean::attributes::AttributeApplicationTime>,
    >,
) -> TermResult<()> {
    {
        use lean_obj::closure::Closure;
        use lean_types::monad::TermFamily;
        let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
        let anonymous = <Name as lean_types::init::prelude::NameApi>::anonymous();
        let is_anonymous = slean_rt::containers::name::quick_cmp(&decl_name, &anonymous)
            == std::cmp::Ordering::Equal;
        type Attribute = lean_types::lean::elab::attributes::Attribute;
        type Time =
            LOption<lean_types::Boxed<lean_types::lean::attributes::AttributeApplicationTime>>;
        let caps = vec![
            decl_name.into_obj(),
            attrs.into_obj(),
            application_time_q.into_obj(),
        ];
        let x = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, move |m, caps, _args| {
            if is_anonymous {
                return Ok(Obj::boxed(0));
            }
            // Like the declaration's body, its attributes may refer to deprecated constants if it
            // is deprecated
            let is_deprecated = {
                use lean_types::lean::elab::attributes::AttributeApi as _;
                let env = m.inner().inner().with_state(|s| {
                    use lean_types::lean::core_m::StateApi as _;
                    s.env().clone()
                });
                let deprecated = crate::elab::options::name_of(&["deprecated"]);
                crate::elab::linter::deprecated::is_deprecated(&env, Name::cast_ref(&caps[0]))
                    || LArray::<Attribute>::cast_ref(&caps[1])
                        .iter()
                        .any(|a| *a.name() == deprecated)
            };
            let body =
                Closure::from_monadic_fn_with::<TermFamily>(caps.to_vec(), 0, |m, caps, _args| {
                    (|| -> TermResult<()> {
                        use lean_types::lean::elab::attributes::AttributeApi as _;
                        let dn = Name::cast_ref(&caps[0]);
                        for attr in LArray::<Attribute>::cast_ref(&caps[1]).iter() {
                            let exporting = attr.kind() as u8
                                != lean_types::lean::attributes::AttributeKind::Local as u8
                                && !crate::core::private_name::is_private_name(dn);
                            let k = Closure::from_monadic_fn_with::<TermFamily>(
                                vec![caps[0].clone(), attr.clone().into_obj(), caps[2].clone()],
                                0,
                                |m, caps, _args| {
                                    apply_attribute(
                                        m,
                                        Name::cast_ref(&caps[0]),
                                        Attribute::cast_ref(&caps[1]),
                                        Time::cast_ref(&caps[2]),
                                    )
                                    .map(|()| Obj::boxed(0))
                                    .map_err(|e| e.into_obj())
                                },
                            );
                            with_exporting(m, k.into_obj(), exporting)?;
                        }
                        Ok(())
                    })()
                    .map(|()| Obj::boxed(0))
                    .map_err(|e| e.into_obj())
                });
            if is_deprecated {
                without_check_deprecated(m, |m| {
                    with_decl_name(m, Name::from_obj(caps[0].clone()), body.into_obj())
                })
                .map_err(|e| e.into_obj())
            } else {
                with_decl_name(m, Name::from_obj(caps[0].clone()), body.into_obj())
                    .map_err(|e| e.into_obj())
            }
        });
        profileit_term(m, "attribute application", &opts, x.into_obj(), anonymous)?;
        Ok(())
    }
}

/// One attribute of `applyAttributesCore`: `withTraceNode`, `withRef attr.stx` and `withLogging`
/// around the attribute's `add`.
fn apply_attribute(
    m: &mut TermM<'_>,
    decl_name: &Name,
    attr: &lean_types::lean::elab::attributes::Attribute,
    application_time_q: &LOption<
        lean_types::Boxed<lean_types::lean::attributes::AttributeApplicationTime>,
    >,
) -> TermResult<()> {
    use lean_types::lean::elab::attributes::AttributeApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let stx = attr.stx().clone();
    let stx_msg = stx.clone();
    let msg = move |_m: &mut TermM<'_>, _r: &TermResult<()>| -> TermResult<MessageData> {
        Ok(MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "applying [",
                )),
                crate::data::vocab::message_format::of_syntax(stx_msg.clone()),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new("]")),
        ))
    };
    let (dn, attr2, time2) = (decl_name.clone(), attr.clone(), application_time_q.clone());
    let body = move |m: &mut TermM<'_>| -> TermResult<()> {
        let r = stx.clone();
        with_ref(m, &r, move |m| {
            let run =
                lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                    vec![
                        dn.clone().into_obj(),
                        attr2.clone().into_obj(),
                        time2.clone().into_obj(),
                    ],
                    0,
                    |m, caps, _args| {
                        run_attribute(
                            m,
                            Name::cast_ref(&caps[0]),
                            Value::cast_ref(&caps[1]),
                            Value::cast_ref(&caps[2]),
                        )
                        .map(|()| Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                    },
                );
            // withLogging (its specialization in applyAttributesCore)
            let run = run.into_obj();
            lean_obj::except::try_catch(
                m,
                |m| run_action(m, &run).map(drop),
                |m, ex| log_exception(m, ex),
            )
        })
    };
    crate::core::rt::trace::with_trace_node(
        m,
        &crate::elab::options::name_of(&["Elab", "attribute"]),
        crate::core::rt::trace::default_trace_result,
        msg,
        body,
        true,
        "",
    )
}

/// `applyAttributesCore`'s check after an attribute of the declaration modifiers' `@[…]` is added:
/// an automation attribute on a deprecated declaration is reported, the hint removing it from the
/// list (`Linter.checkDeprecatedAutomationAttr`).
fn check_deprecated_automation_attr_of(
    m: &mut TermM<'_>,
    decl_name: &Name,
    attr: &lean_types::lean::elab::attributes::Attribute,
) -> TermResult<()> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::elab::attributes::AttributeApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let Some(attrs_stx) = attr.decl_attrs_stx_q().get().cloned() else {
        return Ok(());
    };
    let is_automation = crate::env::attributes::is_automation_attr(attr.name());
    if !crate::tactic_meta::helpers::lift_io_core(m.inner().inner(), is_automation)? {
        return Ok(());
    }
    let range = |s: &Syntax| {
        crate::data::vocab::syntax::get_range_q(s, false)
            .get()
            .map(|r| (r.start().byte_idx().clone(), r.stop().byte_idx().clone()))
    };
    let insts =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&stx_arg(&attrs_stx, 1));
    let attr_range = range(attr.stx());
    let removal_q = match insts
        .iter()
        .position(|inst| range(&stx_arg(inst, 1)) == attr_range)
    {
        Some(i) => crate::elab::linter::deprecated::mk_list_removal_suggestion(
            m.inner_mut().inner_mut(),
            &attrs_stx,
            &insts,
            &lean_obj::Nat::small(i),
        )?,
        None => None,
    };
    crate::elab::linter::deprecated::check_deprecated_automation_attr(
        m.inner_mut(),
        attr.stx(),
        decl_name,
        attr.name(),
        removal_q,
    )
}

/// The attribute implementation's `add`, under an info node when info trees are enabled.
fn run_attribute(
    m: &mut TermM<'_>,
    decl_name: &Name,
    attr: &lean_types::lean::elab::attributes::Attribute,
    application_time_q: &LOption<
        lean_types::Boxed<lean_types::lean::attributes::AttributeApplicationTime>,
    >,
) -> TermResult<()> {
    use crate::elab::info_tree::main::InfoTreeM;
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::attributes::{AttributeImplApi as _, AttributeImplCoreApi as _};
    use lean_types::lean::elab::attributes::AttributeApi as _;
    use lean_types::lean::elab::info_tree::types::{ElabInfo, ElabInfoApi, Info, InfoApi};
    let env = m.inner().inner().with_state(|s| {
        use lean_types::lean::core_m::StateApi as _;
        s.env().clone()
    });
    let attr_impl =
        match crate::env::attributes::get_attribute_impl(env, attr.name().clone()).view() {
            ExceptView::Error { a0 } => {
                use lean_types::init::data::format::basic::{Format, FormatApi};
                let msg = crate::data::vocab::message::message_of_format(Format::text(a0.clone()));
                return crate::core::rt::monad_env::throw_error(m, msg);
            }
            ExceptView::Ok { a0 } => a0.clone(),
        };
    let core = attr_impl.to_attribute_impl_core().clone();
    if let Some(t) = application_time_q.get() {
        if lean_types::BoxedApi::get(t) as u8 != core.application_time() as u8 {
            return Ok(());
        }
    }
    let stx = attr.stx().clone();
    let add = attr_impl.add().clone();
    let kind = attr.kind() as usize;
    let dn = decl_name.clone();
    let attr_run = attr.clone();
    let run = move |m: &mut TermM<'_>| -> TermResult<()> {
        lean_obj::closure::Closure::cast_ref(&add)
            .call(
                m.inner_mut().inner_mut(),
                vec![
                    dn.clone().into_obj(),
                    stx.clone().into_obj(),
                    Obj::boxed(kind),
                ],
            )
            .map(|_| ())
            .map_err(Exception::from_obj)?;
        check_deprecated_automation_attr_of(m, &dn, &attr_run)
    };
    let elaborator = core.r#ref().clone();
    if !m.get_info_state().enabled() {
        return run(m);
    }
    let stx = attr.stx().clone();
    let (el2, stx2) = (elaborator.clone(), stx.clone());
    crate::elab::info_tree::main::with_info_context(
        m,
        move |m| {
            let r = run(m);
            let head = slean_init::core_data::init::prelude::syntax_get_arg(
                &stx2,
                &lean_obj::Nat::from_u64(0),
            );
            if slean_init::core_data::init::prelude::syntax_is_ident(&head)
                || slean_init::core_data::init::meta::defs::syntax_is_atom(&head)
            {
                let ci = lean_types::lean::elab::info_tree::types::CommandInfo::from_obj(
                    ElabInfo::mk(el2.clone(), head).into_obj(),
                );
                crate::elab::info_tree::main::push_info_leaf(m, Info::of_command_info(ci));
            }
            r
        },
        move |_m| {
            let ci = lean_types::lean::elab::info_tree::types::CommandInfo::from_obj(
                ElabInfo::mk(elaborator, stx).into_obj(),
            );
            Ok(Info::of_command_info(ci))
        },
    )
}

mod inlay_hint_paps {
    lean_obj::import! {
        pub pap fn deferred(autos: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_addAutoBoundImplicitsInlayHint___lam__0___boxed" / 7;
    }
}

/// The deferred resolution of `addAutoBoundImplicitsInlayHint`'s hint (its `_lam_0`): the tooltip
/// listing each auto-bound implicit with its type.
#[lean_obj::lean_export(
    "Lean.Elab.Term.addAutoBoundImplicitsInlayHint._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn add_auto_bound_implicits_inlay_hint_deferred(
    m: &mut lean_types::monad::MetaM<'_>,
    autos: Obj,
    ih: Obj,
) -> core::result::Result<Obj, Exception> {
    use lean_types::lean::elab::info_tree::inlay_hints::{InlayHintInfo, InlayHintInfoApi as _};
    let autos_arr = LArray::<Expr>::from_obj(autos);
    let ih = InlayHintInfo::from_obj(ih);
    let mut lines = vec![
        "Automatically-inserted implicit parameters:".to_string(),
        "```lean".to_string(),
    ];
    for a in autos_arr.iter() {
        let n = crate::meta::meta_basic::exports::fvar_id_get_user_name(
            m,
            crate::data::vocab::expr::fvar_id_bang(a),
        )?;
        let name = slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
            .as_str()
            .to_string();
        let ty = crate::meta::infer_type::exports::infer_type_imp(m, a.clone())?;
        let ty = crate::meta::basic_misc::exports::instantiate_mvars_profiling(m, ty)?;
        let fmt = crate::meta::basic_misc::exports::pp_expr(m, ty)?;
        let s = slean_init::core_data::init::data::format::basic::pretty(
            fmt,
            &lean_obj::Nat::from_u64(120),
            lean_obj::Nat::from_u64(0),
            lean_obj::Nat::from_u64(0),
        );
        lines.push(format!("{name} : {}", s.as_str()));
    }
    lines.push("```".to_string());
    Ok(ih
        .with_tooltip_q(LOption::some(LString::new(&lines.join("\n"))))
        .into_obj())
}

/// `addAutoBoundImplicitsInlayHint autos inlayHintPos`: an inlay hint ` {x y …}` at `inlayHintPos`
/// naming the auto-bound implicit free variables (their types shown in the tooltip, resolved
/// lazily).
#[lean_obj::lean_export("Lean.Elab.Term.addAutoBoundImplicitsInlayHint", boxed)]
pub fn add_auto_bound_implicits_inlay_hint(
    m: &mut TermM<'_>,
    autos: &LArray<Expr>,
    inlay_hint_pos: lean_types::init::prelude::PosRaw,
) -> TermResult<()> {
    use lean_types::lean::elab::info_tree::inlay_hints::{
        InlayHint, InlayHintApi, InlayHintInfo, InlayHintInfoApi, InlayHintKind, InlayHintLabel,
        InlayHintLabelApi, InlayHintTextEdit, InlayHintTextEditApi,
    };
    use lean_types::lean::elab::info_tree::types::{Info, InfoApi};
    use lean_types::lean::syntax::{Range, RangeApi};
    let autos: Vec<Expr> = autos
        .iter()
        .filter(|e| crate::data::vocab::expr::is_fvar(e))
        .cloned()
        .collect();
    if autos.is_empty() {
        return Ok(());
    }
    let mut names = Vec::with_capacity(autos.len());
    for a in &autos {
        let n = crate::meta::meta_basic::exports::fvar_id_get_user_name(
            m.inner_mut(),
            crate::data::vocab::expr::fvar_id_bang(a),
        )?;
        names.push(
            slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
                .as_str()
                .to_string(),
        );
    }
    let formatted = LString::new(&format!(" {{{}}}", names.join(" ")));
    let lctx = m.inner().ctx().lctx().clone();
    let edit = InlayHintTextEdit::mk(
        Range::mk(inlay_hint_pos.clone(), inlay_hint_pos.clone()),
        formatted.clone(),
    );
    let info = InlayHintInfo::mk(
        inlay_hint_pos,
        InlayHintLabel::name(formatted),
        LOption::some(lean_types::Boxed::new(InlayHintKind::Parameter)),
        LArray::from_vec(vec![edit]),
        LOption::none(),
        false,
        false,
    );
    let autos_arr = LArray::from_vec(autos);
    let deferred = inlay_hint_paps::deferred(autos_arr.into_obj());
    let hint = InlayHint::mk(info, lctx, deferred.into_obj());
    let custom = crate::elab::info_tree::inlay_hints::to_custom_info(hint);
    crate::elab::info_tree::main::push_info_leaf(m, Info::of_custom_info(custom));
    Ok(())
}

mod wrap_async_paps {
    lean_obj::import! {
        pub pap fn act(meta_st: lean_obj::Obj, term_st: lean_obj::Obj, act: lean_obj::Obj, term_ctx: lean_obj::Obj, meta_ctx: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_wrapAsyncAsSnapshot___redArg___lam__0___boxed" / 9;
    }
}

/// The action `wrapAsyncAsSnapshot` hands to `Core.wrapAsyncAsSnapshot` (its `_lam_0`): `act a`
/// run under the captured term and meta contexts, from the captured states.
#[lean_obj::lean_export(
    "Lean.Elab.Term.wrapAsyncAsSnapshot._redArg._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn wrap_async_as_snapshot_act(
    core: &mut lean_types::monad::CoreM<'_>,
    meta_st: Obj,
    term_st: Obj,
    act: Obj,
    term_ctx: &Obj,
    meta_ctx: &Obj,
    a: Obj,
) -> core::result::Result<Obj, Exception> {
    use lean_obj::monad::{Layer, MonadHandle as _};
    let meta_ctx = lean_types::lean::meta::basic::Context::from_obj(meta_ctx.clone());
    let meta_st = lean_types::lean::meta::basic::State::from_obj(meta_st);
    let term_ctx = lean_types::lean::elab::term::term_elab_m::Context::from_obj(term_ctx.clone());
    let term_st = lean_types::lean::elab::term::term_elab_m::TermState::from_obj(term_st);
    let (r, _) = Layer::run(&meta_ctx, meta_st, core.reborrow(), |meta| {
        let (r, _) = Layer::run(&term_ctx, term_st, meta.reborrow(), |term| {
            lean_obj::closure::Closure::cast_ref(&act).call(term, vec![a])
        });
        r
    });
    r.map_err(Exception::from_obj)
}

/// `wrapAsyncAsSnapshot act cancelTk? desc`: `Core.wrapAsyncAsSnapshot` of `act` run under the
/// current term and meta contexts and (copies of) their states. The action is a closure over an
/// exported Rust function, so the objects it captures are marked when it reaches another thread.
#[lean_obj::lean_export("Lean.Elab.Term.wrapAsyncAsSnapshot", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn wrap_async_as_snapshot(
    m: &mut TermM<'_>,
    act: Obj,
    cancel_tk_q: LOption<lean_types::init::system::cancel_token::CancelToken>,
    desc: LString,
) -> TermResult<Obj> {
    let ctx = m.ctx().clone();
    let st = m.with_state(|s| s.clone());
    let meta_ctx = m.inner().ctx().clone();
    let meta_st = m.inner().with_state(|s| s.clone());
    let core_act = wrap_async_paps::act(
        meta_st.into_obj(),
        st.into_obj(),
        act,
        ctx.into_obj(),
        meta_ctx.into_obj(),
    );
    crate::env::core_m_ops::wrap_async_as_snapshot(
        m.inner_mut().inner_mut(),
        core_act.into_obj(),
        cancel_tk_q,
        desc,
    )
}

mod backtrack_paps {
    lean_obj::import! {
        pub pap fn save_state() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_saveState___boxed" / 7;
        pub pap fn restore_state() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instMonadBacktrackSavedStateTermElabM___lam__0___boxed" / 8;
    }
}

/// `instMonadBacktrackSavedStateTermElabM`: `MonadBacktrack SavedState TermElabM` (`saveState`
/// and `SavedState.restore`, built over exported Rust functions).
#[lean_obj::lean_export(
    "Lean.Elab.Term.instMonadBacktrackSavedStateTermElabM",
    module = "Lean.Elab.Term.TermElabM"
)]
pub fn inst_monad_backtrack_saved_state_term_elab_m()
-> lean_types::lean::util::monad_backtrack::MonadBacktrack<Obj> {
    use lean_types::lean::util::monad_backtrack::MonadBacktrackApi as _;
    lean_types::lean::util::monad_backtrack::MonadBacktrack::mk(
        backtrack_paps::save_state().into_obj(),
        backtrack_paps::restore_state().into_obj(),
    )
}

/// `instMonadBacktrackSavedStateTermElabM`'s `restoreState b := b.restore`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.instMonadBacktrackSavedStateTermElabM._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn inst_monad_backtrack_restore_state(m: &mut TermM<'_>, b: Obj) -> TermResult<Obj> {
    saved_state_restore(m, Value::from_obj(b), false)?;
    Ok(Obj::boxed(0))
}

<<<<<<< branch
/// `withDeprecationContextForSyntax stx x`: `x`, which elaborates `stx` or its macro expansion;
/// when `stx`'s kind is deprecated, `x` reports deprecations only in syntax written by the user
/// (`stx` is reported as a whole, so what its expansion refers to is not reported as well).
pub fn with_deprecation_context_for_syntax<T>(
    m: &mut TermM<'_>,
    stx: &Syntax,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if crate::elab::deprecated_syntax::is_deprecated_syntax(env, &kind) {
        without_check_deprecated_synthetic(m, x)
    } else {
        x(m)
    }
}

/// The export of `withDeprecationContextForSyntax`.
#[lean_obj::lean_export("Lean.Elab.Term.withDeprecationContextForSyntax", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_with_deprecation_context_for_syntax(
    m: &mut TermM<'_>,
    stx: Syntax,
    x: Obj,
) -> TermResult<Obj> {
    with_deprecation_context_for_syntax(m, &stx, |m| {
        Closure::cast_ref(&x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `reportDeprecatedSyntax stx`: `checkDeprecatedSyntax stx` with the term context's macro stack
/// (unless deprecation checks are off, by `withoutCheckDeprecated`, or by
/// `withoutCheckDeprecatedSynthetic` for syntax the user did not write).
pub fn report_deprecated_syntax(m: &mut TermM<'_>, stx: &Syntax) -> TermResult<()> {
    let macro_stack = m.ctx().macro_stack().clone();
    crate::elab::deprecated_syntax::check_deprecated_syntax(
        m.inner_mut().inner_mut(),
        stx,
        &macro_stack,
    )
}

/// The export of `reportDeprecatedSyntax`.
#[lean_obj::lean_export("Lean.Elab.Term.reportDeprecatedSyntax", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn entry_report_deprecated_syntax(m: &mut TermM<'_>, stx: Syntax) -> TermResult<()> {
    report_deprecated_syntax(m, &stx)
}

/// `expandMacroReportingDeprecated? stx`: the macro declaration that expands `stx` and its
/// expansion, if any, with `stx` reported when its kind is deprecated (unlike `expandMacroImpl?`).
pub fn expand_macro_reporting_deprecated_q(
    m: &mut TermM<'_>,
    stx: &Syntax,
) -> TermResult<Option<(Name, Syntax)>> {
    type Expansion = lean_types::Prod<
        Name,
        lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>,
    >;
    // `liftMacroM <| expandMacroImpl? (← getEnv) stx`
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let act = Closure::from_fn_with(
        vec![env.into_obj(), stx.clone().into_obj()],
        2,
        |caps, a| {
            use lean_types::init::prelude::{Context, State};
            crate::elab::util::expand_macro_impl_q(
                Value::from_obj(caps[0].clone()),
                Syntax::from_obj(caps[1].clone()),
                &Context::from_obj(a[0].clone()),
                State::from_obj(a[1].clone()),
            )
            .into_obj()
        },
    );
    let expanded = crate::elab::util::lift_macro_m(m, &act.into_obj())?;
    let Some(p) = LOption::<Expansion>::from_obj(expanded).get().cloned() else {
        return Ok(None);
    };
    use lean_types::ProdApi as _;
    let (decl, stx_new_q) = (p.fst().clone(), p.snd().clone());
    report_deprecated_syntax(m, stx)?;
    // `liftMacroM <| liftExcept stxNew?`
    let act = Closure::from_fn_with(vec![stx_new_q.into_obj()], 2, |caps, a| {
        use lean_types::init::prelude::{ExceptView, ResultApi as _, State};
        type MacroResult =
            lean_types::init::prelude::Result<lean_types::init::prelude::Exception, State, Syntax>;
        let st = State::from_obj(a[1].clone());
        let stx_new_q = lean_types::init::prelude::Except::<
            lean_types::init::prelude::Exception,
            Syntax,
        >::cast_ref(&caps[0]);
        match stx_new_q.view() {
            ExceptView::Ok { a0 } => MacroResult::ok(a0.clone(), st).into_obj(),
            ExceptView::Error { a0 } => MacroResult::error(a0.clone(), st).into_obj(),
            _ => unreachable!("Except has two constructors"),
        }
    });
    let stx_new = Syntax::from_obj(crate::elab::util::lift_macro_m(m, &act.into_obj())?);
    Ok(Some((decl, stx_new)))
}

/// The export of `expandMacroReportingDeprecated?`.
#[lean_obj::lean_export("Lean.Elab.Term.expandMacroReportingDeprecated?", boxed)]
pub fn entry_expand_macro_reporting_deprecated_q(
    m: &mut TermM<'_>,
    stx: Syntax,
) -> TermResult<LOption<lean_types::Prod<Name, Syntax>>> {
    Ok(LOption::from_option(
        expand_macro_reporting_deprecated_q(m, &stx)?
            .map(|(decl, stx_new)| lean_types::Prod::new(decl, stx_new)),
    ))
}

/// `expandMacrosReportingDeprecated stx p`: every macro in `stx` expanded, except in nodes whose
/// kind does not satisfy `p` (by default `by` blocks), deprecated syntax reported as
/// `expandMacroReportingDeprecated?` does.
pub fn expand_macros_reporting_deprecated(
    m: &mut TermM<'_>,
    stx: &Syntax,
    p: &dyn Fn(&Name) -> bool,
) -> TermResult<Syntax> {
    use lean_types::init::prelude::SyntaxView;
    with_ref(m, stx, |m| {
        with_inc_rec_depth(m, |m| {
            let SyntaxView::Node { info, kind, args } = stx.view() else {
                return Ok(stx.clone());
            };
            if !p(kind) {
                return Ok(stx.clone());
            }
            if let Some((_, stx_new)) = expand_macro_reporting_deprecated_q(m, stx)? {
                // `withPushMacroExpansionStack stx stxNew`
                use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
                let ctx = m.ctx().clone();
                let stack = List::cons(
                    MacroStackElem::mk(stx.clone(), stx_new.clone()),
                    ctx.macro_stack().clone(),
                );
                let ctx = ctx.with_macro_stack(stack);
                return crate::meta::term::TermOps::with_term_ctx(m, &ctx, |m| {
                    expand_macros_reporting_deprecated(m, &stx_new, p)
                });
            }
            let mut new_args = Vec::with_capacity(args.len());
            for a in args.iter() {
                new_args.push(expand_macros_reporting_deprecated(m, a, p)?);
            }
            Ok(Syntax::node(
                info.clone(),
                kind.clone(),
                LArray::from_vec(new_args),
            ))
        })
    })
}

/// `expandMacrosReportingDeprecated stx` with its default filter, `(· != ``Parser.Term.byTactic)`.
pub fn expand_macros_reporting_deprecated_default(
    m: &mut TermM<'_>,
    stx: &Syntax,
) -> TermResult<Syntax> {
    expand_macros_reporting_deprecated(m, stx, &|k| k != K_BY_TACTIC.get())
}

/// The export of `expandMacrosReportingDeprecated`.
#[lean_obj::lean_export("Lean.Elab.Term.expandMacrosReportingDeprecated", boxed)]
pub fn entry_expand_macros_reporting_deprecated(
    m: &mut TermM<'_>,
    stx: Syntax,
    p: Closure,
) -> TermResult<Syntax> {
    expand_macros_reporting_deprecated(m, &stx, &|k| {
        p.apply1(k.clone().into_obj()).unbox() == Some(1)
    })
}

||||||| base
=======
static ELABORATOR_STR: lean_obj::LeanLazy<LString> =
    lean_obj::LeanLazy::new(|| LString::new("elaborator"));

>>>>>>> main
/// `elabTermAux expectedType? catchExPostpone implicitLambda stx` (private in Lean): one step of
/// term elaboration in a fresh macro scope: a macro expanded (and its result elaborated), an
/// implicit lambda introduced, the elaboration postponed, or the term elaborators tried.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.elabTermAux",
    boxed
)]
pub fn elab_term_aux(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
    catch_ex_postpone: bool,
    implicit_lambda: bool,
    stx: Syntax,
) -> TermResult<Expr> {
    // Lean v4.37.0: deprecated syntax is reported through `expandMacroReportingDeprecated?` (a
    // macro) or `reportDeprecatedSyntax` (an elaborated node), and the expansion or elaboration
    // runs under `withDeprecationContextForSyntax`.
    {
        use lean_types::init::prelude::SyntaxView;
        use lean_types::lean::elab::term::term_elab_m::{
            ContextApi as _, UseImplicitLambdaResultView,
        };
        if matches!(stx.view(), SyntaxView::Missing) {
            return mk_synthetic_sorry_for(m, expected_type_q);
        }
        with_fresh_macro_scope_r(m, |m| {
            with_inc_rec_depth(m, |m| {
                let has_trace = {
                    use crate::core::rt::core_m::CoreOps as _;
                    crate::core::rt::trace::TraceM::trace_core(m)
                        .options()
                        .has_trace()
                };
                let body = |m: &mut TermM<'_>| -> TermResult<Expr> {
                    crate::env::core_m_ops::check_system(
                        m.inner_mut().inner_mut(),
                        ELABORATOR_STR.get().clone(),
                    )?;
<<<<<<< branch
                    let result = match expand_macro_reporting_deprecated_q(m, &stx)? {
                        Some((decl, stx_new)) => {
                            let caps = vec![
                                stx.clone().into_obj(),
                                stx_new.into_obj(),
                                expected_type_q.clone().into_obj(),
                            ];
                            let inner =
                                Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                                    caps,
                                    0,
                                    move |m, caps, _| {
                                        let (s_before, s_new) = (
                                            Syntax::from_obj(caps[0].clone()),
                                            Syntax::from_obj(caps[1].clone()),
                                        );
                                        let x = Closure::from_monadic_fn_with::<
                                            lean_types::monad::TermFamily,
                                        >(
                                            vec![caps[1].clone(), caps[2].clone(), caps[0].clone()],
                                            0,
                                            move |m, caps, _| {
                                                let s_new2 = Syntax::from_obj(caps[0].clone());
                                                let s_before2 = Syntax::from_obj(caps[2].clone());
                                                // `withRef stxNew <| withDeprecationContextForSyntax stx <| …`
                                                with_ref(m, &s_new2.clone(), |m| {
                                                    with_deprecation_context_for_syntax(
                                                        m,
                                                        &s_before2,
                                                        |m| {
                                                            elab_term_aux(
                                                                m,
                                                                LOption::<Expr>::from_obj(
                                                                    caps[1].clone(),
                                                                ),
                                                                catch_ex_postpone,
                                                                implicit_lambda,
                                                                s_new2.clone(),
                                                            )
                                                        },
                                                    )
                                                })
                                                .map(Value::into_obj)
                                                .map_err(|e| e.into_obj())
                                            },
                                        );
                                        with_macro_expansion(m, s_before, s_new, x.into_obj())
                                            .map_err(|e| e.into_obj())
                                    },
                                );
                            with_term_info_context_prime(
                                m,
                                decl,
                                stx.clone(),
                                inner.into_obj(),
                                expected_type_q.clone(),
                                LOption::none(),
                                false,
                                false,
                            )?
                        }
||||||| base
                    if m.ctx().check_deprecated() {
                        let ms = m.ctx().macro_stack().clone();
                        let env = m.inner().inner().with_state(|s| s.env().clone());
                        crate::elab::deprecated_syntax::check_deprecated_syntax_with(
                            env,
                            &stx,
                            &ms,
                            |r, msg| {
                                crate::core::rt::log::log_lint_if(
                                    m,
                                    crate::lean_globals::lean::elab::deprecated_syntax::SYNTAX
                                        .get(),
                                    r,
                                    msg,
                                )
                            },
                        )?;
                    }
                    let env = m.inner().inner().with_state(|s| s.env().clone());
                    let act = Closure::from_fn_with(
                        vec![env.into_obj(), stx.clone().into_obj()],
                        2,
                        |caps, a| {
                            use lean_types::init::prelude::{Context, State};
                            crate::elab::util::expand_macro_impl_q(
                                Value::from_obj(caps[0].clone()),
                                Syntax::from_obj(caps[1].clone()),
                                &Context::from_obj(a[0].clone()),
                                State::from_obj(a[1].clone()),
                            )
                            .into_obj()
                        },
                    );
                    let expanded = crate::elab::util::lift_macro_m(m, &act.into_obj())?;
                    type Expansion = lean_types::Prod<
                        Name,
                        lean_types::init::prelude::Except<
                            lean_types::init::prelude::Exception,
                            Syntax,
                        >,
                    >;
                    let result = match LOption::<Expansion>::from_obj(expanded).get().cloned() {
                        Some(p) => {
                            use lean_types::ProdApi as _;
                            let (decl, stx_new_q) = (p.fst().clone(), p.snd().clone());
                            // `liftMacroM <| liftExcept stxNew?`
                            let act =
                                Closure::from_fn_with(vec![stx_new_q.into_obj()], 2, |caps, a| {
                                    use lean_types::init::prelude::{
                                        ExceptView, ResultApi as _, State,
                                    };
                                    let st = State::from_obj(a[1].clone());
                                    let stx_new_q = lean_types::init::prelude::Except::<
                                        lean_types::init::prelude::Exception,
                                        Syntax,
                                    >::cast_ref(
                                        &caps[0]
                                    );
                                    match stx_new_q.view() {
                                        ExceptView::Ok { a0 } => {
                                            lean_types::init::prelude::Result::<
                                                lean_types::init::prelude::Exception,
                                                State,
                                                Syntax,
                                            >::ok(
                                                a0.clone(), st
                                            )
                                            .into_obj()
                                        }
                                        ExceptView::Error { a0 } => {
                                            lean_types::init::prelude::Result::<
                                                lean_types::init::prelude::Exception,
                                                State,
                                                Syntax,
                                            >::error(
                                                a0.clone(), st
                                            )
                                            .into_obj()
                                        }
                                        _ => unreachable!("Except has two constructors"),
                                    }
                                });
                            let stx_new = Syntax::from_obj(crate::elab::util::lift_macro_m(
                                m,
                                &act.into_obj(),
                            )?);
                            let caps = vec![
                                stx.clone().into_obj(),
                                stx_new.into_obj(),
                                expected_type_q.clone().into_obj(),
                            ];
                            let inner =
                                Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                                    caps,
                                    0,
                                    move |m, caps, _| {
                                        let (s_before, s_new) = (
                                            Syntax::from_obj(caps[0].clone()),
                                            Syntax::from_obj(caps[1].clone()),
                                        );
                                        let x = Closure::from_monadic_fn_with::<
                                            lean_types::monad::TermFamily,
                                        >(
                                            vec![caps[1].clone(), caps[2].clone()],
                                            0,
                                            move |m, caps, _| {
                                                let s_new2 = Syntax::from_obj(caps[0].clone());
                                                with_ref(m, &s_new2.clone(), |m| {
                                                    elab_term_aux(
                                                        m,
                                                        LOption::<Expr>::from_obj(caps[1].clone()),
                                                        catch_ex_postpone,
                                                        implicit_lambda,
                                                        s_new2.clone(),
                                                    )
                                                })
                                                .map(Value::into_obj)
                                                .map_err(|e| e.into_obj())
                                            },
                                        );
                                        with_macro_expansion(m, s_before, s_new, x.into_obj())
                                            .map_err(|e| e.into_obj())
                                    },
                                );
                            with_term_info_context_prime(
                                m,
                                decl,
                                stx.clone(),
                                inner.into_obj(),
                                expected_type_q.clone(),
                                LOption::none(),
                                false,
                                false,
                            )?
                        }
=======
                    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
                    let env = m.inner().inner().with_state(|s| s.env().clone());
                    if m.ctx().check_deprecated() {
                        let ms = m.ctx().macro_stack().clone();
                        crate::elab::deprecated_syntax::check_deprecated_syntax_with_kind(
                            env.clone(),
                            &stx,
                            &kind,
                            &ms,
                            |r, msg| {
                                crate::core::rt::log::log_lint_if(
                                    m,
                                    crate::lean_globals::lean::elab::deprecated_syntax::SYNTAX
                                        .get(),
                                    r,
                                    msg,
                                )
                            },
                        )?;
                    }
                    let result = match crate::elab::util::expand_macro_r(m, env, &stx, &kind)? {
                        Some((decl, stx_new)) => with_term_info_context_r(
                            m,
                            decl,
                            stx.clone(),
                            expected_type_q.clone(),
                            |m| {
                                with_macro_expansion_r(m, stx.clone(), stx_new.clone(), |m| {
                                    with_ref(m, &stx_new, |m| {
                                        elab_term_aux(
                                            m,
                                            expected_type_q.clone(),
                                            catch_ex_postpone,
                                            implicit_lambda,
                                            stx_new.clone(),
                                        )
                                    })
                                })
                            },
                        )?,
>>>>>>> main
                        None => {
                            report_deprecated_syntax(m, &stx)?;
                            let stx2 = stx.clone();
                            with_deprecation_context_for_syntax(
                                m,
                                &stx2,
                                |m| -> TermResult<Expr> {
                                    let use_implicit =
                                        if implicit_lambda && m.ctx().implicit_lambda() {
                                            Some(use_implicit_lambda(
                                                m,
                                                stx.clone(),
                                                expected_type_q.clone(),
                                            )?)
                                        } else {
                                            None
                                        };
                                    Ok(match use_implicit.as_ref().map(|u| u.view()) {
                                        Some(UseImplicitLambdaResultView::Yes {
                                            expected_type,
                                        }) => elab_implicit_lambda(
                                            m,
                                            stx.clone(),
                                            catch_ex_postpone,
                                            expected_type.clone(),
                                        )?,
                                        Some(UseImplicitLambdaResultView::Postpone) => {
                                            if m.ctx().may_postpone() {
                                                if catch_ex_postpone {
                                                    postpone_elab_term(
                                                        m,
                                                        stx.clone(),
                                                        expected_type_q.clone(),
                                                    )?
                                                } else {
                                                    return Err(
                                                        crate::elab::exception::postpone_exception(
                                                        ),
                                                    );
                                                }
                                            } else {
                                                elab_using_elab_fns(
                                                    m,
                                                    stx.clone(),
                                                    expected_type_q.clone(),
                                                    catch_ex_postpone,
                                                )?
                                            }
                                        }
<<<<<<< branch
                                        _ => elab_using_elab_fns(
||||||| base
                                    } else {
                                        elab_using_elab_fns(
=======
                                    } else {
                                        elab_using_elab_fns_with_kind(
>>>>>>> main
                                            m,
                                            stx.clone(),
                                            &kind,
                                            expected_type_q.clone(),
                                            catch_ex_postpone,
<<<<<<< branch
                                        )?,
                                    })
                                },
                            )?
||||||| base
                                        )?
                                    }
                                }
                                _ => elab_using_elab_fns(
                                    m,
                                    stx.clone(),
                                    expected_type_q.clone(),
                                    catch_ex_postpone,
                                )?,
                            }
=======
                                        )?
                                    }
                                }
                                #[cfg(feature = "elab-shadow")]
                                _ => crate::elab::elab_shadow::shadow_elab_term(
                                    m,
                                    &stx,
                                    &kind,
                                    &expected_type_q,
                                    catch_ex_postpone,
                                )?,
                                #[cfg(not(feature = "elab-shadow"))]
                                _ => {
                                    if let Some(e) = crate::elab::arena_elab::try_elab_term(
                                        m,
                                        &stx,
                                        &kind,
                                        &expected_type_q,
                                    )? {
                                        e
                                    } else {
                                        elab_using_elab_fns_with_kind(
                                            m,
                                            stx.clone(),
                                            &kind,
                                            expected_type_q.clone(),
                                            catch_ex_postpone,
                                        )?
                                    }
                                }
                            }
>>>>>>> main
                        }
                    };
                    if has_trace {
                        let rcls = ELAB_STEP_RESULT.get();
                        if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), rcls) {
                            crate::core::rt::trace::add_trace(
                                m,
                                rcls,
                                crate::data::vocab::message_format::of_expr_port(result.clone()),
                            )?;
                        }
                    }
                    Ok(result)
                };
                if !has_trace {
                    return body(m);
                }
                let cls = ELAB_STEP.get();
                let tag = slean_init::core_data::init::data::to_string::name::name_to_string(
                    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()),
                    true,
                );
                let (et_msg, stx_msg) = (expected_type_q.clone(), stx.clone());
                let msg = move |_: &mut TermM<'_>, _: &TermResult<Expr>| {
                    let et = match et_msg.get() {
                        Some(e) => crate::data::vocab::message_format::of_expr_port(e.clone()),
                        None => crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new("<not-available>"),
                        ),
                    };
                    let t = |s: &str| {
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new(s),
                        )
                    };
                    Ok(MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(t("expected type: "), et),
                            t(", term\n"),
                        ),
                        crate::data::vocab::message_format::of_syntax(stx_msg),
                    ))
                };
                crate::core::rt::trace::with_trace_node(
                    m,
                    cls,
                    crate::core::rt::trace::default_trace_result,
                    msg,
                    body,
                    true,
                    tag.as_str(),
                )
            })
        })
    }
}

crate::static_name! {
    ELAB_STEP = "Elab.step";
    ELAB_STEP_RESULT = "Elab.step.result";
}

mod parent_decl_paps {
    lean_obj::import! {
        pub pap fn get_decl_name_q() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_getDeclName_x3f___boxed" / 7;
        pub pap fn get_auto_implicits() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instMonadAutoImplicitsTermElabM___lam__0___boxed" / 7;
    }
}

/// `instMonadParentDeclTermElabM`: `MonadParentDecl TermElabM` (a one-field structure:
/// `getParentDeclName? := getDeclName?`).
#[lean_obj::lean_export(
    "Lean.Elab.Term.instMonadParentDeclTermElabM",
    module = "Lean.Elab.Term.TermElabM"
)]
pub fn inst_monad_parent_decl_term_elab_m() -> Obj {
    parent_decl_paps::get_decl_name_q().into_obj()
}

/// `instMonadAutoImplicitsTermElabM`: `MonadAutoImplicits TermElabM` (a one-field structure).
#[lean_obj::lean_export(
    "Lean.Elab.Term.instMonadAutoImplicitsTermElabM",
    module = "Lean.Elab.Term.TermElabM"
)]
pub fn inst_monad_auto_implicits_term_elab_m() -> Obj {
    parent_decl_paps::get_auto_implicits().into_obj()
}

/// `instMonadAutoImplicitsTermElabM`'s `getAutoImplicits`: the auto-bound implicits collected so
/// far (none outside an auto-bound context).
#[lean_obj::lean_export("Lean.Elab.Term.instMonadAutoImplicitsTermElabM._lam_0", via = "Lean.Elab.Term.TermElabM", owned_slots = [0], boxed)]
pub fn inst_monad_auto_implicits_get(m: &mut TermM<'_>) -> TermResult<Obj> {
    use lean_types::lean::elab::auto_bound::AutoBoundImplicitContextApi as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    Ok(match m.ctx().auto_bound_implicit_context().get() {
        Some(c) => {
            let vars = lean_types::lean::data::persistent_array::PersistentArray::<Expr>::from_obj(
                c.bound_variables().clone(),
            );
            crate::data::data::persistent_array::to_array(&vars).into_obj()
        }
        None => LArray::<Expr>::new().into_obj(),
    })
}

/// `MVarErrorInfo.logError.appendExtra extraMsg? msg` (private in Lean): `msg` with the extra
/// message composed (preserving its kind), when there is one.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.MVarErrorInfo.logError.appendExtra"
)]
pub fn mvar_error_info_log_error_append_extra(
    extra_msg_q: LOption<MessageData>,
    msg: MessageData,
) -> MessageData {
    match extra_msg_q.get().cloned() {
        Some(extra) => crate::data::vocab::message::compose_preserving_kind(msg, extra),
        None => msg,
    }
}

/// `MVarErrorInfo.logError.addArgName mvarErrorInfo msg extra` (private in Lean): `msg` with
/// `extra` and the metavariable's argument name appended, unless it has none or the name has
/// macro scopes.
#[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.MVarErrorInfo.logError.addArgName", boxed, red_arg(x0 borrowed, x1, x2, x4 borrowed, void), red_arg_boxed)]
pub fn mvar_error_info_log_error_add_arg_name(
    m: &mut TermM<'_>,
    info: &lean_types::lean::elab::term::term_elab_m::MVarErrorInfo,
    msg: MessageData,
    extra: LString,
) -> TermResult<MessageData> {
    use lean_types::lean::elab::term::term_elab_m::{MVarErrorInfoApi as _, TermStateApi as _};
    let names = m.with_state(|s| s.mvar_arg_names().clone());
    let found = {
        use lean_types::lean::expr::MVarIdApi as _;
        use slean_rt::containers::tree_map::TreeMapExt as _;
        lean_types::lean_std::data::tree_map::basic::TreeMap::<MVarId, Name>::cast_ref(&names)
            .get(
                |a, b| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
                info.mvar_id(),
            )
            .cloned()
    };
    let Some(arg_name) = found else {
        return Ok(msg);
    };
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&arg_name) {
        return Ok(msg);
    }
    use lean_types::init::data::format::basic::FormatApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let msg = MessageData::compose(
        msg,
        crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(extra),
        ),
    );
    let name = MessageData::compose(
        MessageData::compose(
            text(" `"),
            crate::data::vocab::message::message_of_name(arg_name),
        ),
        text("`"),
    );
    Ok(MessageData::compose(msg, name))
}

/// `TermElabM.run x ctx s`: `x` from `MetaM` under the elaborator's `isDefEq` configuration
/// (`withConfig setElabConfig`), over `ctx` and a fresh state reference holding `s`; the result
/// and the final state.
#[lean_obj::lean_export("Lean.Elab.Term.TermElabM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn term_elab_m_run(
    m: &mut lean_types::monad::MetaM<'_>,
    x: Obj,
    ctx: lean_types::lean::elab::term::term_elab_m::Context,
    s: lean_types::lean::elab::term::term_elab_m::TermState,
) -> core::result::Result<
    lean_types::Prod<Obj, lean_types::lean::elab::term::term_elab_m::TermState>,
    Exception,
> {
    let (a, s2) = term_elab_m_run_with(m, ctx, s, |tm| run(tm, &x))?;
    Ok(lean_types::Prod::new(a, s2))
}

/// [`term_elab_m_run`] of a Rust `TermElabM` action (`setElabConfig` on the Meta configuration,
/// then the action from `ctx` and `s`), without making it a Lean closure.
pub fn term_elab_m_run_with<A>(
    m: &mut lean_types::monad::MetaM<'_>,
    ctx: lean_types::lean::elab::term::term_elab_m::Context,
    s: lean_types::lean::elab::term::term_elab_m::TermState,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<A>,
) -> core::result::Result<(A, lean_types::lean::elab::term::term_elab_m::TermState), Exception> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let mctx = m.ctx().clone();
    let cfg = crate::elab::config::set_elab_config(
        crate::meta::basic_state::exports::context_config(&mctx),
    );
    let mctx =
        mctx.with_keyed_config(crate::meta::basic_state::exports::config_to_config_with_key(cfg));
    m.with_ctx(&mctx, |m| {
        let (r, s2) = lean_obj::monad::Layer::run(&ctx, s, m.reborrow(), |tm| {
            tm.with_inner(|meta| meta.reborrow(), |t| x(t))
        });
        Ok((r?, s2))
    })
}

/// `TermElabM.run' x ctx s`: `TermElabM.run`'s result alone.
#[lean_obj::lean_export("Lean.Elab.Term.TermElabM.run'", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn term_elab_m_run_prime(
    m: &mut lean_types::monad::MetaM<'_>,
    x: Obj,
    ctx: lean_types::lean::elab::term::term_elab_m::Context,
    s: lean_types::lean::elab::term::term_elab_m::TermState,
) -> core::result::Result<Obj, Exception> {
    use lean_types::ProdApi as _;
    Ok(term_elab_m_run(m, x, ctx, s)?.fst().clone())
}

/// `ppGoal mvarId`: `Meta.ppGoal`.
#[lean_obj::lean_export("Lean.Elab.Term.ppGoal", boxed, red_arg(x0 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn pp_goal(
    m: &mut TermM<'_>,
    mvar_id: &MVarId,
) -> TermResult<lean_types::init::data::format::basic::Format> {
    crate::meta::pp_goal::exports::pp_goal(m.inner_mut(), mvar_id)
}

type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

fn derivable_ref() -> lean_obj::monad::LeanRef<NameSet> {
    lean_obj::monad::LeanRef::<NameSet>::new(
        crate::lean_globals::lean::elab::term::term_elab_m::DERIVABLE_REF
            .get()
            .clone(),
    )
    .expect("derivableRef is a reference")
}

// spec 011 FR32: the modules whose initializers registered each derivable class (builtin ones stay
// visible everywhere), so that an environment sees only its imports' deriving handlers.
static DERIVABLE_TAGS: crate::env::environment::KeyedTags =
    crate::env::environment::KeyedTags::new();

/// `hasDerivingHandler className`: whether `className` was registered as derivable (an `IO` caller
/// has no environment: every registration counts).
#[lean_obj::lean_export("Lean.Elab.Term.hasDerivingHandler", io, boxed)]
pub fn has_deriving_handler(
    class_name: &Name,
) -> core::result::Result<bool, lean_types::init::system::io_error::Error> {
    derivable(None, class_name)
}

/// [`has_deriving_handler`] as `env` sees the registrations, when there is one (spec 011 FR32).
pub fn derivable(
    env: Option<&lean_types::lean::environment::LeanEnvironment>,
    class_name: &Name,
) -> core::result::Result<bool, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::tree_set::TreeSetExt as _;
    Ok(derivable_ref()
        .get()
        .contains(slean_rt::containers::name::quick_cmp, class_name)
        && env.is_none_or(|env| DERIVABLE_TAGS.visible(env, class_name)))
}

/// `registerDerivableClass className`: `className` registered as derivable, only while initializing or
/// importing modules (`Lean.initializing`, not `IO.initializing`: imported initializers count).
#[lean_obj::lean_export("Lean.Elab.Term.registerDerivableClass", io, boxed)]
pub fn register_derivable_class(
    class_name: Name,
) -> core::result::Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::init::system::io_error::ErrorApi as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    if !crate::data::util::importing_flag::initializing() {
        return Err(lean_types::init::system::io_error::Error::user_error(
            LString::new(
                "failed to register derivable class, it can only be registered during initialization",
            ),
        ));
    }
    DERIVABLE_TAGS.note(&class_name);
    let r = derivable_ref();
    let s = r.get();
    r.set(s.insert(slean_rt::containers::name::quick_cmp, class_name));
    Ok(())
}

/// `elabFixedTermElab`: the `elabToSyntax% i` term elaborated by the `i`-th fixed term elaborator
/// of the context.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.elabToSyntax",
    decl = "Lean.Elab.Term.elabFixedTermElab",
    lean_src = "Lean/Elab/Term/TermElabM.lean:855"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabFixedTermElab", boxed)]
pub fn elab_fixed_term_elab(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::message::MessageDataApi as _;
    let Some(idx) = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(
        &slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::from_u64(1)),
    )
    .get()
    .cloned() else {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    };
    let elabs = m.ctx().fixed_term_elabs().clone();
    let Some(fe) = idx.to_u64().and_then(|i| elabs.get(i as usize)).cloned() else {
        let text = |s: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
        };
        let num = |n: &lean_obj::Nat| {
            use lean_types::init::data::format::basic::FormatApi as _;
            crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(LString::new(&n.to_string())),
            )
        };
        let msg = MessageData::compose(
            MessageData::compose(text("Fixed term elaborator "), num(&idx)),
            text(" not found. There were only "),
        );
        let msg = MessageData::compose(
            MessageData::compose(msg, num(&lean_obj::Nat::from_u64(elabs.len() as u64))),
            text(" fixed term elaborators registered."),
        );
        return throw_error(m, msg);
    };
    lean_obj::closure::Closure::cast_ref(&fe)
        .call(m, vec![expected_type_q.into_obj()])
        .map(Expr::from_obj)
        .map_err(Exception::from_obj)
}

mod elab_to_syntax_paps {
    lean_obj::import! {
        pub pap fn fixed_term_elab(hint_q: lean_obj::Obj, fixed_term_elab: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_elabToSyntax___redArg___lam__0___boxed" / 10;
    }
}

/// The fixed term elaborator `elabToSyntax` registers (its `_lam_0`): the hint traced under
/// `Elab.step`, then `fixedTermElab ty?`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.elabToSyntax._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn elab_to_syntax_fixed_term_elab(
    m: &mut TermM<'_>,
    hint_q: &Obj,
    fixed_term_elab: Obj,
    ty_q: Obj,
) -> TermResult<Obj> {
    if let Some(hint) = LOption::<MessageData>::from_obj(hint_q.clone())
        .get()
        .cloned()
    {
        let cls = crate::elab::options::name_of(&["Elab", "step"]);
        if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), &cls) {
            use lean_types::lean::message::MessageDataApi as _;
            let msg = MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "elabToSyntax hint: ",
                )),
                hint,
            );
            crate::core::rt::trace::add_trace(m, &cls, msg)?;
        }
    }
    lean_obj::closure::Closure::cast_ref(&fixed_term_elab)
        .call(m, vec![ty_q])
        .map_err(Exception::from_obj)
}

/// `elabToSyntax fixedTermElab k hint? ref`: `k` applied to `elabToSyntax% i`, the syntax standing
/// for `fixedTermElab` (registered as the context's `i`-th fixed term elaborator).
#[lean_obj::lean_export("Lean.Elab.Term.elabToSyntax", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_to_syntax(
    m: &mut TermM<'_>,
    fixed_term_elab: Obj,
    k: Obj,
    hint_q: LOption<MessageData>,
    r#ref: &Syntax,
) -> TermResult<Obj> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let ctx = m.ctx().clone();
    let elabs = ctx.fixed_term_elabs().clone();
    let f = elab_to_syntax_paps::fixed_term_elab(hint_q.into_obj(), fixed_term_elab);
    let info = slean_init::core_data::init::prelude::source_info_from_ref(r#ref, false);
    let none = lean_types::init::prelude::SourceInfo::from_obj(lean_obj::Obj::boxed(2));
    let stx = Syntax::node(
        info,
        crate::elab::quot::name(&["Lean", "Parser", "Term", "elabToSyntax"]),
        LArray::from_vec(vec![
            Syntax::atom(none.clone(), LString::new("elabToSyntax% ")),
            slean_init::core_data::init::meta::defs::syntax_mk_nat_lit(
                lean_obj::Nat::from_u64(elabs.len() as u64),
                none,
            )
            .raw()
            .clone(),
        ]),
    );
    let ctx = ctx.with_fixed_term_elabs(elabs.push(f.into_obj()));
    m.with_ctx(&ctx, |m| {
        lean_obj::closure::Closure::cast_ref(&k)
            .call(m, vec![stx.into_obj()])
            .map_err(Exception::from_obj)
    })
}

/// `instToStringLVal.levelsToString levels`: `.{u,v}` (nothing for no levels).
#[lean_obj::lean_export("Lean.Elab.Term.instToStringLVal.levelsToString")]
pub fn inst_to_string_lval_levels_to_string(
    levels: lean_types::List<lean_types::lean::level::Level>,
) -> LString {
    if levels.iter().next().is_none() {
        return LString::new("");
    }
    // `levels.map toString` (`Level.instToString`)
    let to_string = crate::lean_globals::lean::level::INST_TO_STRING
        .get()
        .clone()
        .into_obj();
    let strs: Vec<String> = levels
        .iter()
        .map(|l| {
            LString::from_obj(Closure::cast_ref(&to_string).apply(vec![l.clone().into_obj()]))
                .as_str()
                .to_string()
        })
        .collect();
    LString::new(&format!(".{{{}}}", strs.join(",")))
}

/// The function of `instToStringLVal`: the field index or name with its explicit universe levels.
#[lean_obj::lean_export("Lean.Elab.Term.instToStringLVal._lam_0")]
pub fn inst_to_string_lval_fn(x: Obj) -> Obj {
    use lean_types::lean::elab::term::term_elab_m::{LVal, LValView};
    match LVal::from_obj(x).view() {
        LValView::FieldIdx { i, levels, .. } => LString::new(&format!(
            "{}{}",
            i,
            inst_to_string_lval_levels_to_string(levels.clone()).as_str()
        ))
        .into_obj(),
        LValView::FieldName { name, levels, .. } => LString::new(&format!(
            "{}{}",
            name.as_str(),
            inst_to_string_lval_levels_to_string(levels.clone()).as_str()
        ))
        .into_obj(),
        _ => unreachable!("LVal has two constructors"),
    }
}

/// The function of `instToStringMVarErrorKind`.
#[lean_obj::lean_export("Lean.Elab.Term.instToStringMVarErrorKind._lam_0", boxed)]
pub fn inst_to_string_mvar_error_kind_fn(x: &Obj) -> Obj {
    use lean_types::lean::elab::term::term_elab_m::{MVarErrorKind, MVarErrorKindView};
    let s = match MVarErrorKind::cast_ref(x).view() {
        MVarErrorKindView::ImplicitArg { .. } => "implicitArg",
        MVarErrorKindView::Hole => "hole",
        MVarErrorKindView::Custom { .. } => "custom",
        _ => unreachable!("MVarErrorKind has three constructors"),
    };
    LString::new(s).into_obj()
}

/// The function of `instToStringSyntheticMVarKind`.
#[lean_obj::lean_export("Lean.Elab.Term.instToStringSyntheticMVarKind._lam_0", boxed)]
pub fn inst_to_string_synthetic_mvar_kind_fn(x: &Obj) -> Obj {
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarKind, SyntheticMVarKindView};
    let s = match SyntheticMVarKind::cast_ref(x).view() {
        SyntheticMVarKindView::TypeClass { .. } => "typeclass",
        SyntheticMVarKindView::Coe { .. } => "coe",
        SyntheticMVarKindView::Tactic { .. } => "tactic",
        SyntheticMVarKindView::Postponed { .. } => "postponed",
        _ => unreachable!("SyntheticMVarKind has four constructors"),
    };
    LString::new(s).into_obj()
}

mod to_string_paps {
    lean_obj::import! {
        pub pap fn lval() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instToStringLVal___lam__0" / 1;
        pub pap fn mvar_error_kind() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instToStringMVarErrorKind___lam__0___boxed" / 1;
        pub pap fn synthetic_mvar_kind() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instToStringSyntheticMVarKind___lam__0___boxed" / 1;
    }
}

/// `instToStringLVal : ToString LVal` (a one-method class: the instance is its function).
#[lean_obj::lean_export("Lean.Elab.Term.instToStringLVal", module = "Lean.Elab.Term.TermElabM")]
pub fn inst_to_string_lval() -> Obj {
    to_string_paps::lval().into_obj()
}

/// `instToStringMVarErrorKind : ToString MVarErrorKind`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.instToStringMVarErrorKind",
    module = "Lean.Elab.Term.TermElabM"
)]
pub fn inst_to_string_mvar_error_kind() -> Obj {
    to_string_paps::mvar_error_kind().into_obj()
}

/// `instToStringSyntheticMVarKind : ToString SyntheticMVarKind`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.instToStringSyntheticMVarKind",
    module = "Lean.Elab.Term.TermElabM"
)]
pub fn inst_to_string_synthetic_mvar_kind() -> Obj {
    to_string_paps::synthetic_mvar_kind().into_obj()
}

/// `TermElabM.toIO x ctxCore sCore ctxMeta sMeta ctx s`: `x` run as `IO` from the given contexts
/// and states, returning its value with the final core, meta and term states.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.TermElabM.toIO", erased = [0], io, boxed, red_arg(x1, x2, x3, x4 borrowed, x5, x6, x7, void), red_arg_boxed)]
pub fn term_elab_m_to_io(
    x: Obj,
    ctx_core: lean_types::lean::core_m::Context,
    s_core: lean_types::lean::core_m::State,
    ctx_meta: &lean_types::lean::meta::basic::Context,
    s_meta: lean_types::lean::meta::basic::State,
    ctx: lean_types::lean::elab::term::term_elab_m::Context,
    s: lean_types::lean::elab::term::term_elab_m::TermState,
) -> core::result::Result<
    lean_types::Prod<
        Obj,
        lean_types::Prod<
            lean_types::lean::core_m::State,
            lean_types::Prod<
                lean_types::lean::meta::basic::State,
                lean_types::lean::elab::term::term_elab_m::TermState,
            >,
        >,
    >,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::ProdApi as _;
    let run = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![x, ctx.into_obj(), s.into_obj()],
        0,
        |m, caps, _| {
            term_elab_m_run(
                m,
                caps[0].clone(),
                Value::from_obj(caps[1].clone()),
                Value::from_obj(caps[2].clone()),
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    );
    let r: lean_types::Prod<
        lean_types::Prod<Obj, lean_types::lean::elab::term::term_elab_m::TermState>,
        lean_types::Prod<lean_types::lean::core_m::State, lean_types::lean::meta::basic::State>,
    > = lean_obj::retype(crate::meta::basic_misc::exports::meta_m_to_io(
        run.into_obj(),
        ctx_core,
        s_core,
        ctx_meta.clone(),
        s_meta,
    )?);
    let (a_s, cores) = (r.fst().clone(), r.snd().clone());
    let (a, s) = (a_s.fst().clone(), a_s.snd().clone());
    let (s_core, s_meta) = (cores.fst().clone(), cores.snd().clone());
    Ok(lean_types::Prod::new(
        a,
        lean_types::Prod::new(s_core, lean_types::Prod::new(s_meta, s)),
    ))
}

/// `TacticFinishedSnapshot.transform s trans`: `s` with each further snapshot task's tree mapped
/// through `trans` (synchronous `Task.map`s whose Rust closures run on the tasks' threads).
#[lean_obj::lean_export("Lean.Elab.Tactic.TacticFinishedSnapshot.transform")]
pub fn tactic_finished_snapshot_transform(
    s: lean_types::lean::elab::term::term_elab_m::TacticFinishedSnapshot,
    trans: lean_types::lean::language::basic::SnapshotTreeTransform,
) -> lean_types::lean::elab::term::term_elab_m::TacticFinishedSnapshot {
    use lean_types::lean::elab::term::term_elab_m::TacticFinishedSnapshotApi as _;
    use lean_types::lean::language::basic::{SnapshotTask, SnapshotTaskApi as _};
    // `s.moreSnaps.map (·.map (sync := true) (·.transform trans))`
    let more: Vec<SnapshotTask<Obj>> = s
        .more_snaps()
        .iter()
        .map(|t| {
            let f = lean_obj::closure::Closure::from_fn_with(
                vec![trans.clone().into_obj()],
                1,
                |caps, args| {
                    let tree =
                        lean_types::lean::language::basic::SnapshotTree::from_obj(args[0].clone());
                    crate::elab::language::basic::tree_transform(
                        tree,
                        lean_types::lean::language::basic::SnapshotTreeTransform::cast_ref(
                            &caps[0],
                        ),
                    )
                },
            );
            let t = SnapshotTask::<Obj>::from_obj(t.clone().into_obj());
            let (stx, range) = (t.stx_q().clone(), t.reporting_range().clone());
            crate::elab::language::basic::snapshot_task_map(t, f.into_obj(), stx, range, true)
        })
        .collect();
    s.with_more_snaps(Value::from_obj(lean_obj::LArray::from_vec(more).into_obj()))
}

/// `applyTransform`'s map of the finished task (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.Tactic.TacticParsedSnapshot.applyTransform._lam_0")]
pub fn tactic_parsed_snapshot_apply_transform_finished(transform: Obj, x: Obj) -> Obj {
    tactic_finished_snapshot_transform(Value::from_obj(x), Value::from_obj(transform)).into_obj()
}

/// `applyTransform`'s map of the inner task (its `_lam_1`): the inner snapshot under the composed
/// transformation, without subsequent steps.
#[lean_obj::lean_export("Lean.Elab.Tactic.TacticParsedSnapshot.applyTransform._lam_1")]
pub fn tactic_parsed_snapshot_apply_transform_inner(transform: Obj, x: Obj) -> Obj {
    use lean_types::lean::elab::term::term_elab_m::{
        TacticParsedSnapshot, TacticParsedSnapshotApi as _,
    };
    let snap = TacticParsedSnapshot::from_obj(x);
    let transformed = crate::elab::language::basic::transformed_snap_compose(
        Value::from_obj(transform),
        Value::from_obj(snap.transformed().clone().into_obj()),
    );
    TacticParsedSnapshot::mk(Value::from_obj(transformed.into_obj()), LArray::new()).into_obj()
}

mod apply_transform_paps {
    lean_obj::import! {
        pub pap fn finished(transform: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_TacticParsedSnapshot_applyTransform___lam__0" / 2;
        pub pap fn inner(transform: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_TacticParsedSnapshot_applyTransform___lam__1" / 2;
    }
}

/// `TacticParsedSnapshot.applyTransform s`: the transformation pushed one level in (the snapshot
/// and syntax transformed, the tasks mapped through it; the maps' closures are `import!` paps of
/// exported Rust functions, as they run on the tasks' threads).
#[lean_obj::lean_export("Lean.Elab.Tactic.TacticParsedSnapshot.applyTransform")]
pub fn tactic_parsed_snapshot_apply_transform(
    s: lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
) -> Obj {
    use lean_types::lean::elab::term::term_elab_m::{
        TacticParsedSnapshotApi as _, TacticParsedSnapshotInner, TacticParsedSnapshotInnerApi as _,
    };
    use lean_types::lean::language::basic::{SnapshotTaskApi as _, TransformedSnapApi as _};
    let transformed = s.transformed();
    let raw: TacticParsedSnapshotInner<Obj> = Value::from_obj(transformed.raw().clone().into_obj());
    let transform = transformed.transform().clone();
    let snap =
        crate::elab::language::basic::snapshot_transform(raw.to_snapshot().clone(), &transform);
    let stx = crate::elab::language::basic::transform_syntax(transform.clone(), raw.stx().clone());
    let inner = match raw.inner_q().get() {
        None => LOption::none(),
        Some(t) => {
            let f = apply_transform_paps::inner(transform.clone().into_obj());
            LOption::some(crate::elab::language::basic::snapshot_task_map(
                t.clone(),
                f.into_obj(),
                t.stx_q().clone(),
                t.reporting_range().clone(),
                true,
            ))
        }
    };
    let fin: lean_types::lean::language::basic::SnapshotTask<Obj> =
        Value::from_obj(raw.finished().clone().into_obj());
    let f = apply_transform_paps::finished(transform.into_obj());
    let finished = crate::elab::language::basic::snapshot_task_map(
        fin.clone(),
        f.into_obj(),
        fin.stx_q().clone(),
        fin.reporting_range().clone(),
        true,
    );
    TacticParsedSnapshotInner::<Obj>::mk(
        Value::from_obj(snap),
        stx,
        inner,
        Value::from_obj(finished.into_obj()),
    )
    .into_obj()
}

/// `mkTermElabAttributeUnsafe ref`: the `term_elab` attribute (builtin `builtin_term_elab`) of
/// `TermElab`s, keyed by `Lean.Parser.Term` parser names.
#[lean_obj::lean_export("Lean.Elab.Term.mkTermElabAttributeUnsafe", io, boxed)]
pub fn mk_term_elab_attribute_unsafe(
    r#ref: Name,
) -> core::result::Result<
    lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<Obj>,
    lean_types::init::system::io_error::Error,
> {
    use crate::elab::options::name_of;
    crate::elab::util::mk_elab_attribute(
        name_of(&["builtin_term_elab"]),
        name_of(&["term_elab"]),
        name_of(&["Lean", "Parser", "Term"]),
        name_of(&["Lean", "Elab", "Term", "TermElab"]),
        LString::new("term"),
        r#ref,
    )
}

/// `FixedTermElab.toFixedTermElabRefImpl m`: `m` itself (`unsafeCast`).
#[lean_obj::lean_export("Lean.Elab.Term.FixedTermElab.toFixedTermElabRefImpl", boxed)]
pub fn fixed_term_elab_to_fixed_term_elab_ref_impl(m: &Obj) -> Obj {
    m.clone()
}

/// `FixedTermElabRef.toFixedTermElabImpl m expectedType?`: the elaborator `m` (cast back) run on
/// `expectedType?`.
#[lean_obj::lean_export("Lean.Elab.Term.FixedTermElabRef.toFixedTermElabImpl", boxed)]
pub fn fixed_term_elab_ref_to_fixed_term_elab_impl(
    m: &mut TermM<'_>,
    f: Obj,
    expected_type_q: LOption<Expr>,
) -> TermResult<Expr> {
    Closure::cast_ref(&f)
        .call(m, vec![expected_type_q.into_obj()])
        .map(Expr::from_obj)
        .map_err(Exception::from_obj)
}

/// `forEachExprWithExposedLevelMVars.visitLevel f u e` as compiled callers call it (private in
/// Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.forEachExprWithExposedLevelMVars.visitLevel",
    boxed
)]
pub fn for_each_expr_with_exposed_level_mvars_visit_level_export(
    m: &mut TermM<'_>,
    f: Obj,
    u: &lean_types::lean::level::Level,
    e: Expr,
) -> TermResult<()> {
    for_each_expr_with_exposed_level_mvars_visit_level(m, u, &e, &f)
}

<<<<<<< branch
/// `throwError msg` in `TermElabM` (`Lean.throwError` through
/// `instAddErrorMessageContextTermElabM`): the reference improved by the macro stack
/// (`getBetterRef`), the message given the full context (`addMessageContextFull`) and the macro
/// stack (`addMacroStack`).
pub fn throw_error<T>(m: &mut TermM<'_>, msg: MessageData) -> TermResult<T> {
    use lean_types::lean::exception::ExceptionApi as _;
    let r = m.inner().inner().ctx().r#ref().clone();
    let (r, msg) = add_error_context(m, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwError msg` in `TermElabM`: [`throw_error`] (`instAddErrorMessageContextTermElabM`'s
/// context: the better reference, the full message context and the macro stack).
pub fn term_throw_error(m: &mut TermM<'_>, msg: MessageData) -> TermResult<lean_obj::Obj> {
    throw_error(m, msg)
}

/// TermElabM's `AddErrorMessageContext.add ref msg`: the better reference given the macro stack,
/// the message in its full context, then the macro stack (under `pp.macroStack`).
pub fn add_error_context(
    m: &mut TermM<'_>,
    r: Syntax,
    msg: MessageData,
) -> TermResult<(Syntax, MessageData)> {
    let macro_stack = m.ctx().macro_stack().clone();
    let r = crate::elab::util::get_better_ref(&r, &macro_stack);
    let msg = add_message_context_full(m.inner_mut(), msg);
    // `addMacroStack` reads `getOptions`.
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let msg = crate::elab::util::add_macro_stack_msg(&opts, msg, &macro_stack);
    Ok((r, msg))
}

/// `getConstVal constName` in `TermElabM` (Lean/MonadEnv.lean): the environment's constant value,
/// else the unknown-constant error (slean_core's `throwUnknownConstant` with TermElabM's error
/// context).
pub fn get_const_val(
    m: &mut TermM<'_>,
    n: Name,
) -> TermResult<lean_types::lean::declaration::ConstantVal> {
    let env = m.inner().inner().with_state(|s| s.env().clone());
    match crate::env::environment::find_const_val_q(env, n.clone(), false).get() {
        Some(v) => Ok(v.clone()),
        None => {
            crate::core::rt::monad_env::throw_unknown_constant_with(m, n, &mut add_error_context)
        }
    }
}
||||||| base
/// `throwError msg` in `TermElabM` (`Lean.throwError` through
/// `instAddErrorMessageContextTermElabM`): the reference improved by the macro stack
/// (`getBetterRef`), the message given the full context (`addMessageContextFull`) and the macro
/// stack (`addMacroStack`).
pub fn throw_error<T>(m: &mut TermM<'_>, msg: MessageData) -> TermResult<T> {
    use lean_types::lean::exception::ExceptionApi as _;
    let r = m.inner().inner().ctx().r#ref().clone();
    let (r, msg) = add_error_context(m, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwError msg` in `TermElabM`: [`throw_error`], the `instAddErrorMessageContextTermElabM` path
/// compiled Lean's specialization (`throwError._at_.….elabTermAux.spec_0.spec_3.spec_9`) takes.
pub fn term_throw_error(m: &mut TermM<'_>, msg: MessageData) -> TermResult<lean_obj::Obj> {
    throw_error(m, msg)
}

/// TermElabM's `AddErrorMessageContext.add ref msg`: the better reference given the macro stack,
/// the message in its full context, then the macro stack (under `pp.macroStack`).
pub fn add_error_context(
    m: &mut TermM<'_>,
    r: Syntax,
    msg: MessageData,
) -> TermResult<(Syntax, MessageData)> {
    let macro_stack = m.ctx().macro_stack().clone();
    let r = crate::elab::util::get_better_ref(&r, &macro_stack);
    let msg = add_message_context_full(m.inner_mut(), msg);
    // `addMacroStack` reads `getOptions`.
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let msg = crate::elab::util::add_macro_stack_msg(&opts, msg, &macro_stack);
    Ok((r, msg))
}

/// `getConstVal constName` in `TermElabM` (Lean/MonadEnv.lean): the environment's constant value,
/// else the unknown-constant error (slean_core's `throwUnknownConstant` with TermElabM's error
/// context).
pub fn get_const_val(
    m: &mut TermM<'_>,
    n: Name,
) -> TermResult<lean_types::lean::declaration::ConstantVal> {
    let env = m.inner().inner().with_state(|s| s.env().clone());
    match crate::env::environment::find_const_val_q(env, n.clone(), false).get() {
        Some(v) => Ok(v.clone()),
        None => {
            crate::core::rt::monad_env::throw_unknown_constant_with(m, n, &mut add_error_context)
        }
    }
}
=======
pub use crate::core::rt::monad_env::{get_const_val, throw_error};
>>>>>>> main

/// `Lean.throwError` specialized in `ElimApp.mkElimApp` (`TermElabM`): [`throw_error`].
/// Over any view of the message (spec 016: hand-written callers hold a `MessageData`, the
/// export glue an `Obj`; the same object).
#[lean_obj::lean_export(
    "Lean.throwError._at_.Lean.Elab.Tactic.ElimApp.mkElimApp.spec_3._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed,
    types(x0 = "lean_obj::Obj")
)]
pub fn throw_error_spec<M: lean_obj::Value>(m: &mut TermM<'_>, msg: M) -> TermResult<Obj> {
    throw_error(m, MessageData::from_obj(msg.into_obj()))
}

/// `instantiateMVars e` in `TermElabM` (specialized in `MVarErrorInfo.logError`).
/// Over any view of the expression (spec 016: hand-written callers hold an `Expr`, the export
/// glue an `Obj`; the same object).
#[lean_obj::lean_export(
    "Lean.instantiateMVars._at_.Lean.Elab.Term.MVarErrorInfo.logError.spec_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed,
    types(x0 = "lean_obj::Obj")
)]
pub fn instantiate_mvars_spec<E: lean_obj::Value>(m: &mut TermM<'_>, e: E) -> TermResult<E> {
    use crate::meta::basic::MetaOps as _;
    Ok(E::from_obj(
        m.inner_mut()
            .instantiate_mvars(Expr::from_obj(e.into_obj()))
            .into_obj(),
    ))
}

/// [`mvar_id_is_assigned_spec`] with typed views (spec 016: Rust callers call it directly).
pub fn mvar_id_is_assigned_typed(
    m: &mut TermM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
) -> TermResult<bool> {
    Ok(mvar_id_is_assigned_spec(m, lean_obj::Value::as_obj(mvar_id))?.unbox() == Some(1))
}

/// `mvarId.isAssigned` in `TermElabM` (specialized in `synthesizeInstMVarCore`): whether the metavariable context assigns it.
#[lean_obj::lean_export(
    "Lean.MVarId.isAssigned._at_.Lean.Elab.Term.synthesizeInstMVarCore.spec_1",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn mvar_id_is_assigned_spec(m: &mut TermM<'_>, mvar_id: &Obj) -> TermResult<Obj> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let assigned = m
        .inner()
        .with_state(|s| s.mctx().e_assignment().contains(MVarId::cast_ref(mvar_id)));
    Ok(Obj::boxed(assigned as usize))
}

/// `addMessageContextFull msg` in `MetaM` (`MetaM`'s `addMessageContext`): the message in the
/// environment, metavariable context, local context and options.
pub fn add_message_context_full(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: MessageData,
) -> MessageData {
    // slean_core's shared MetaM `addMessageContextFull` (it never throws)
    use crate::core::rt::trace::TraceM as _;
    m.add_message_context(msg)
        .expect("addMessageContextFull in MetaM does not throw")
}

/// `throwError msg` in `MetaM` (`Lean.throwError` through
/// `instAddErrorMessageContextOfAddMessageContextOfMonad`): the message given the full context.
pub fn meta_throw_error<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: MessageData,
) -> TermResult<T> {
    crate::meta::synth_instance::throw_error(m, msg)
}

/// `Lean.throwError` specialized in `throwTypeMismatchError` (`MetaM`): [`meta_throw_error`].
#[lean_obj::lean_export("Lean.throwError._at_.Lean.Elab.Term.throwTypeMismatchError.spec_0", erased = [0], via = "Lean.Meta.MetaM", boxed)]
pub fn meta_throw_error_spec(m: &mut lean_types::monad::MetaM<'_>, msg: Obj) -> TermResult<Obj> {
    meta_throw_error(m, MessageData::from_obj(msg))
}

/// `panic msg` in `TermElabM`: the message reported, then `default`, which is `throw default`.
pub(crate) fn term_panic<T>(msg: LString) -> TermResult<T> {
    Err(lean_types::externs::init::prelude::panic_core::<Exception>(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION.get(),
        msg,
    ))
}

/// `withMacroExpansion beforeStx afterStx x` in `TermElabM`: `x` with the expansion on the macro
/// stack, the trees it adds under a macro expansion info node (`withMacroExpansionInfo`, its
/// local context read after `x`).
pub(crate) fn with_macro_expansion_r<T: Value>(
    m: &mut TermM<'_>,
    before: Syntax,
    after: Syntax,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoApi as _, InfoTree, InfoTreeApi as _, MacroExpansionInfo,
        MacroExpansionInfoApi as _,
    };
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
    let (b, a) = (before.clone(), after.clone());
    crate::elab::info_tree::main::with_info_tree_context_with(
        m,
        |m| {
            let ctx = m.ctx().clone();
            let stack = List::cons(MacroStackElem::mk(b, a), ctx.macro_stack().clone());
            let ctx = ctx.with_macro_stack(stack);
            m.with_ctx(&ctx, x)
        },
        |m, trees| {
            let lctx = m.inner().ctx().lctx().clone();
            let info = Info::of_macro_expansion_info(MacroExpansionInfo::mk(lctx, before, after));
            Ok(InfoTree::node(info, trees))
        },
    )
}

pub fn with_macro_expansion(
    m: &mut TermM<'_>,
    before: Syntax,
    after: Syntax,
    x: Obj,
) -> TermResult<Obj> {
    with_macro_expansion_r(m, before, after, |m| run(m, &x))
}

/// `withExporting x isExporting` in `TermElabM` (Lean/Environment.lean): `x` with the environment's
/// exporting flag set (put back after, also on error); nothing changes outside a module or when the
/// flag already has that value (`modifyEnv` resets the caches).
pub fn with_exporting(m: &mut TermM<'_>, x: Obj, is_exporting: bool) -> TermResult<Obj> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || old == is_exporting {
        return run(m, &x);
    }
    crate::meta::imports::meta_modify_env(m.inner_mut(), |e| {
        crate::env::environment::set_exporting(e, is_exporting)
    });
    let r = run(m, &x);
    crate::meta::imports::meta_modify_env(m.inner_mut(), |e| {
        crate::env::environment::set_exporting(e, old)
    });
    r
}

/// `throwNamedError name msg` in `TermElabM`: [`throw_error`] of the message tagged with the error
/// name.
pub fn throw_named_error<T>(m: &mut TermM<'_>, name: Name, msg: MessageData) -> TermResult<T> {
    throw_error(
        m,
        crate::data::vocab::message::tag_with_error_name(msg, name),
    )
}

/// Runs the `TermElabM` action `x` (an object).
pub(crate) fn run_action(m: &mut TermM<'_>, x: &Obj) -> TermResult<Obj> {
    run(m, x)
}

/// `liftMacroM`'s instances at `TermElabM`: Core's environment, options, names, reference,
/// macro scopes and recursion depth (lifted through `MetaM`), `TermElabM`'s `throwErrorAt` (its
/// macro stack) and traces with the full message context.
impl crate::elab::util::MacroLiftM for TermM<'_> {
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        self.inner().inner().with_state(|s| s.env().clone())
    }
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options {
        crate::env::core_m_ops::checked_options(self.inner().inner().ctx())
    }
    fn macro_curr_namespace(&mut self) -> Name {
        self.inner()
            .inner()
            .ctx()
            .to_cold()
            .curr_namespace()
            .clone()
    }
    fn macro_open_decls(&mut self) -> List<lean_types::lean::data::open_decl::OpenDecl> {
        self.inner().inner().ctx().to_cold().open_decls().clone()
    }
    fn macro_ref(&mut self) -> Syntax {
        self.inner().inner().ctx().r#ref().clone()
    }
    fn macro_curr_macro_scope(&mut self) -> lean_obj::Nat {
        self.inner()
            .inner()
            .ctx()
            .to_cold()
            .curr_macro_scope()
            .clone()
    }
    fn macro_quot_context(&mut self) -> Name {
        // CoreM's `MonadQuotation.getContext`: the context's `quotContext`.
        self.inner().inner().ctx().to_cold().quot_context().clone()
    }
    fn macro_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner().inner().ctx().curr_rec_depth().clone()
    }
    fn macro_max_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner().inner().ctx().to_cold().max_rec_depth().clone()
    }
    fn next_macro_scope(&mut self) -> lean_obj::Nat {
        use lean_types::lean::core_m::StateApi as _;
        self.inner()
            .inner()
            .with_state(|s| s.next_macro_scope().clone())
    }
    fn set_next_macro_scope(&mut self, n: lean_obj::Nat) {
        use lean_types::lean::core_m::StateApi as _;
        self.inner_mut()
            .inner_mut()
            .state()
            .update(|s| s.with_next_macro_scope(n));
    }
    fn macro_error_at(&mut self, r: Syntax, msg: MessageData) -> Exception {
        match with_ref(self, &r, |m| throw_error::<_, ()>(m, msg)) {
            Err(e) => e,
            Ok(()) => unreachable!("throwError returns no value"),
        }
    }
    fn macro_record_extra_mod_use(&mut self, decl_name: Name) -> TermResult<()> {
        crate::elab::term_ops::record_extra_mod_use_from_decl(self, decl_name, true)
    }
    fn macro_trace(&mut self, cls: Name, msg: MessageData) -> TermResult<()> {
        crate::core::rt::trace::trace(self, &cls, || msg)
    }
}

/// `liftMacroM`'s instances at `TacticM`: `TermElabM`'s, lifted.
impl crate::elab::util::MacroLiftM for lean_types::monad::TacticM<'_> {
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        self.inner_mut().macro_env()
    }
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options {
        self.inner_mut().macro_options()
    }
    fn macro_curr_namespace(&mut self) -> Name {
        self.inner_mut().macro_curr_namespace()
    }
    fn macro_open_decls(&mut self) -> List<lean_types::lean::data::open_decl::OpenDecl> {
        self.inner_mut().macro_open_decls()
    }
    fn macro_ref(&mut self) -> Syntax {
        self.inner_mut().macro_ref()
    }
    fn macro_curr_macro_scope(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_curr_macro_scope()
    }
    fn macro_quot_context(&mut self) -> Name {
        self.inner_mut().macro_quot_context()
    }
    fn macro_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_rec_depth()
    }
    fn macro_max_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_max_rec_depth()
    }
    fn next_macro_scope(&mut self) -> lean_obj::Nat {
        self.inner_mut().next_macro_scope()
    }
    fn set_next_macro_scope(&mut self, n: lean_obj::Nat) {
        self.inner_mut().set_next_macro_scope(n)
    }
    fn macro_error_at(&mut self, r: Syntax, msg: MessageData) -> Exception {
        self.inner_mut().macro_error_at(r, msg)
    }
    fn macro_record_extra_mod_use(&mut self, decl_name: Name) -> TermResult<()> {
        self.inner_mut().macro_record_extra_mod_use(decl_name)
    }
    fn macro_trace(&mut self, cls: Name, msg: MessageData) -> TermResult<()> {
        self.inner_mut().macro_trace(cls, msg)
    }
}

/// `liftMacroM x` in `TermElabM`: [`crate::elab::util::lift_macro_m`].
pub fn lift_macro_m_spec(m: &mut TermM<'_>, x: Obj) -> TermResult<Obj> {
    crate::elab::util::lift_macro_m(m, &x)
}

/// `logException ex` in `TermElabM` (Lean.Elab.Util): an error logged at its reference, an
/// internal exception logged by name unless it is an abort or an interrupt.
pub fn log_exception(m: &mut TermM<'_>, ex: Exception) -> TermResult<()> {
    crate::core::rt::log::log_exception(m, &ex)
}

/// `nestedExceptionToMessageData ex` in `TermElabM` (Lean.Elab.Util): the exception's message,
/// with its `line:column` in front when it is not at the current reference's position.
pub fn nested_exception_to_message_data(m: &mut TermM<'_>, ex: &Exception) -> MessageData {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::data::position::PositionApi as _;
    use lean_types::lean::message::MessageDataApi as _;
    // getRefPos
    let core_ctx = m.inner().inner().ctx().clone();
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(core_ctx.r#ref(), false);
    let pos = pos
        .get()
        .map(|p| p.byte_idx().clone())
        .unwrap_or_else(|| lean_obj::Nat::from_u64(0));
    let ex_pos = slean_init::core_data::init::prelude::syntax_get_pos_q(
        &crate::env::exception::get_ref(ex),
        false,
    );
    let msg = crate::env::exception::to_message_data(ex.clone());
    match ex_pos.get() {
        Some(p) if *p.byte_idx() != pos => {
            let fm = core_ctx.to_cold().file_map().clone();
            let position = crate::data::data::position::to_position(fm, p);
            let text = |s: &str| {
                use lean_types::init::data::format::basic::FormatApi as _;
                crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::text(LString::new(s)),
                )
            };
            let s = crate::data::vocab::message_format::string_to_message_data_port;
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text(&position.line().to_string()),
                            s(LString::new(":")),
                        ),
                        text(&position.column().to_string()),
                    ),
                    s(LString::new(" ")),
                ),
                msg,
            )
        }
        _ => msg,
    }
}

/// `throwErrorWithNestedErrors msg exs` in `TermElabM`: `throwError "{msg}, errors
/// {toMessageList (exs.map nestedExceptionToMessageData)}"`.
pub fn throw_error_with_nested_errors<T>(
    m: &mut TermM<'_>,
    msg: MessageData,
    exs: LArray<Exception>,
) -> TermResult<T> {
    use lean_types::lean::message::MessageDataApi as _;
    let msgs: Vec<MessageData> = exs
        .iter()
        .map(|ex| nested_exception_to_message_data(m, ex))
        .collect();
    let msg = MessageData::compose(
        MessageData::compose(
            msg,
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                ", errors ",
            )),
        ),
        crate::data::vocab::message_format::to_message_list(LArray::from_vec(msgs)),
    );
    throw_error(m, msg)
}

/// `getDelayedMVarRoot mvarId` (Lean/MetavarContext.lean): the end of the chain of delayed
/// assignments' pending metavariables from `mvarId`.
pub fn get_delayed_mvar_root(m: &mut TermM<'_>, mvar_id: MVarId) -> MVarId {
    use lean_types::lean::metavar_context::{
        DelayedMetavarAssignmentApi as _, MetavarContextApi as _,
    };
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    let mut id = mvar_id;
    while let Some(d) = mctx.d_assignment().find(&id) {
        id = d.mvar_id_pending().clone();
    }
    id
}

/// `withDeclNameForAuxNaming name x` (Lean/CoreM.lean) in `TermElabM`: `x` with Core's auxiliary
/// declaration name generator reset to `name` (put back after, also on error), unless it already
/// has that prefix.
pub fn with_decl_name_for_aux_naming(m: &mut TermM<'_>, name: Name, x: &Obj) -> TermResult<Obj> {
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi as _, StateApi as _};
    let ngen = m.inner().inner().with_state(|s| s.aux_decl_n_gen().clone());
    if lean_types::externs::init::prelude::name_beq(ngen.name_prefix(), &name) {
        return run(m, x);
    }
    let fresh = DeclNameGenerator::mk(name, lean_obj::Nat::from_u64(1), List::nil());
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(fresh));
    let r = run(m, x);
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(ngen));
    r
}

/// `withAuxDecl shortDeclName type declName k` in `TermElabM` (`map1MetaM` over
/// `withAuxDeclImp`, src/Lean/Meta/Basic.lean): `k` (a `TermElabM` continuation, an object)
/// applied to the new auxiliary declaration's free variable, run with the term context and state
/// inside the `MetaM` scope; the term state it leaves is kept, also on error.
pub fn with_aux_decl(
    m: &mut TermM<'_>,
    short_decl_name: Name,
    ty: Expr,
    decl_name: Name,
    k: Obj,
) -> TermResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let mut final_state = None;
    let meta = m.inner_mut();
    let fvar_id = meta.mk_fresh_fvar_id();
    let lctx = crate::data::vocab::local_context::mk_aux_decl(
        meta.lctx().clone(),
        fvar_id.clone(),
        short_decl_name,
        ty.clone(),
        decl_name,
    );
    let fvar = Expr::fvar(fvar_id);
    let r = meta.with_lctx(lctx, |meta| {
        crate::meta::scoped::with_new_fvar(meta, fvar, ty, |meta, fvar| {
            let (r, s) = lean_obj::monad::Layer::run(&tctx, st0, meta.reborrow(), |term| {
                let act = Closure::cast_ref(&k).apply(vec![fvar.into_obj()]);
                run(term, &act)
            });
            final_state = Some(s);
            r
        })
    });
    if let Some(s) = final_state {
        m.state().set(s);
    }
    r
}

/// `withLocalDecl name bi type k kind` in `TermElabM` (`map1MetaM` over `withLocalDeclImp`): `k`
/// (a `TermElabM` continuation, an object) applied to the new free variable, run with the term
/// context and state inside the `MetaM` scope; the term state it leaves is kept, also on error.
pub fn with_local_decl(
    m: &mut TermM<'_>,
    name: Name,
    bi: u8,
    ty: Expr,
    k: Obj,
    kind: u8,
) -> TermResult<Obj> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::expr::BinderInfo;
    let bi = match bi {
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        3 => BinderInfo::InstImplicit,
        _ => BinderInfo::Default,
    };
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let mut final_state = None;
    let r = crate::meta::scoped::with_local_decl_imp(
        m.inner_mut(),
        name,
        bi,
        ty,
        kind,
        |meta, fvar| {
            let (r, s) = lean_obj::monad::Layer::run(&tctx, st0, meta.reborrow(), |term| {
                let act = Closure::cast_ref(&k).apply(vec![fvar.into_obj()]);
                run(term, &act)
            });
            final_state = Some(s);
            r
        },
    );
    if let Some(s) = final_state {
        m.state().set(s);
    }
    r
}

/// `forallBoundedTelescope type maxFVars? k cleanupAnnotations whnfType` in `TermElabM`
/// (`map2MetaM` over `forallTelescopeReducingAux`): `k` (a `TermElabM` continuation, an object)
/// applied to the telescope's free variables and body, run with the term context and state inside
/// the `MetaM` scope; the term state it leaves is kept, also on error.
pub fn forall_bounded_telescope(
    m: &mut TermM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    k: Obj,
    cleanup: bool,
    whnf_type: bool,
) -> TermResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let mut final_state = None;
    let r = m.inner_mut().forall_telescope_reducing_aux(
        ty,
        max_fvars,
        cleanup,
        whnf_type,
        |meta, xs, body| {
            let (r, s) = lean_obj::monad::Layer::run(&tctx, st0, meta.reborrow(), |term| {
                Closure::cast_ref(&k)
                    .call(
                        term,
                        vec![LArray::from_vec(xs.to_vec()).into_obj(), body.into_obj()],
                    )
                    .map_err(Exception::from_obj)
            });
            final_state = Some(s);
            r
        },
    );
    if let Some(s) = final_state {
        m.state().set(s);
    }
    r
}

/// Runs `k` (a `TermElabM` continuation, an object, applied to `args`) under a term layer with
/// `tctx` and the state `st0` from inside a `MetaM` scope; the state it leaves goes to `out`.
fn run_term_cont(
    meta: &mut lean_types::monad::MetaM<'_>,
    tctx: &lean_types::lean::elab::term::term_elab_m::Context,
    st0: lean_types::lean::elab::term::term_elab_m::TermState,
    k: &Obj,
    args: Vec<Obj>,
    out: &mut Option<lean_types::lean::elab::term::term_elab_m::TermState>,
) -> TermResult<Obj> {
    use lean_obj::monad::MonadHandle as _;
    let (r, s) = lean_obj::monad::Layer::run(tctx, st0, meta.reborrow(), |term| {
        Closure::cast_ref(k)
            .call(term, args)
            .map_err(Exception::from_obj)
    });
    *out = Some(s);
    r
}

/// `forallTelescopeReducing type k whnfType cleanupAnnotations` in `TermElabM` (`map2MetaM`):
/// `k` (a `TermElabM` continuation, an object) applied to the telescope.
pub fn forall_telescope_reducing(
    m: &mut TermM<'_>,
    ty: Expr,
    k: Obj,
    whnf_type: bool,
    cleanup: bool,
) -> TermResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let mut out = None;
    let r = m
        .inner_mut()
        .forall_telescope_reducing(ty, cleanup, whnf_type, |meta, xs, body| {
            run_term_cont(
                meta,
                &tctx,
                st0,
                &k,
                vec![LArray::from_vec(xs.to_vec()).into_obj(), body.into_obj()],
                &mut out,
            )
        });
    if let Some(s) = out {
        m.state().set(s);
    }
    r
}

/// `forallTelescope type k cleanupAnnotations` in `TermElabM` (`map2MetaM`): `k` (a `TermElabM`
/// continuation, an object) applied to the telescope.
pub fn forall_telescope(m: &mut TermM<'_>, ty: Expr, k: Obj, cleanup: bool) -> TermResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let mut out = None;
    let r = m
        .inner_mut()
        .forall_telescope(ty, cleanup, |meta, xs, body| {
            run_term_cont(
                meta,
                &tctx,
                st0,
                &k,
                vec![LArray::from_vec(xs.to_vec()).into_obj(), body.into_obj()],
                &mut out,
            )
        });
    if let Some(s) = out {
        m.state().set(s);
    }
    r
}

/// `forallTelescopeReducing type k whnfType cleanupAnnotations` in `MetaM`: `k` (a `MetaM`
/// continuation, an object) applied to the telescope.
pub fn meta_forall_telescope_reducing(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: Expr,
    k: Obj,
    whnf_type: bool,
    cleanup: bool,
) -> TermResult<Obj> {
    use crate::meta::basic::MetaOps as _;
    m.forall_telescope_reducing(ty, cleanup, whnf_type, |meta, xs, body| {
        Closure::cast_ref(&k)
            .call(
                meta,
                vec![LArray::from_vec(xs.to_vec()).into_obj(), body.into_obj()],
            )
            .map_err(Exception::from_obj)
    })
}

/// `getConstInfoInduct constName` in `TermElabM` (Lean/MonadEnv.lean): the inductive type's
/// value, else ``"`{.ofConstName constName}` is not an inductive type"``.
pub fn get_const_info_induct(
    m: &mut TermM<'_>,
    n: Name,
) -> TermResult<lean_types::lean::declaration::InductiveVal> {
    let env = m.inner().inner().with_state(|s| s.env().clone());
    match crate::env::monad_env::is_inductive_core_q(env, n.clone()).get() {
        Some(v) => Ok(v.clone()),
        None => {
            let s = |t: &str| {
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
            };
            let msg = MessageData::compose(
                MessageData::compose(
                    s("`"),
                    crate::data::vocab::message_format::of_const_name_port(n, false),
                ),
                s("` is not an inductive type"),
            );
            throw_error(m, msg)
        }
    }
}

/// `mkUnknownIdentifierMessage msg declHint` (Lean/Exception.lean) in `TermElabM`: slean_core's
/// `mkUnknownIdentifierMessageCore`, tagged as an unknown identifier.
pub fn mk_unknown_identifier_message(
    m: &mut TermM<'_>,
    msg: MessageData,
    decl_hint: &Name,
) -> MessageData {
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let msg = crate::core::rt::monad_env::mk_unknown_identifier_message_core(&env, msg, decl_hint);
    MessageData::tagged(
        crate::lean_globals::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
            .get()
            .clone(),
        msg,
    )
}

/// `throwUnknownIdentifierAt ref msg declHint` in `TermElabM`: `throwErrorAt ref` of the tagged
/// message.
pub fn throw_unknown_identifier_at<T>(
    m: &mut TermM<'_>,
    r: &Syntax,
    msg: MessageData,
    decl_hint: &Name,
) -> TermResult<T> {
    let msg = mk_unknown_identifier_message(m, msg, decl_hint);
    with_ref(m, r, |m| throw_error(m, msg))
}

/// `isInaccessiblePrivateName n` (Lean/ResolveName.lean) in `TermElabM`: a private name is
/// inaccessible from the public scope (unless `backward.privateInPublic`, which warns under
/// `backward.privateInPublic.warn`), and in the private scope when it comes from a module
/// imported without `import all` (in the module system).
pub fn is_inaccessible_private_name(m: &mut TermM<'_>, n: &Name) -> TermResult<bool> {
    use lean_types::lean::environment::{EffectiveImportApi as _, EnvironmentHeaderApi as _};
    use lean_types::lean::setup::ImportApi as _;
    if !crate::core::private_name::is_private_name(n) {
        return Ok(false);
    }
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let exporting = env.is_exporting();
    let private_in_public = crate::core::rt::options::get_bool(
        &opts,
        &crate::elab::options::name_of(&["backward", "privateInPublic"]),
        false,
    );
    if exporting && !private_in_public {
        return Ok(true);
    }
    // checkPrivateInPublic n
    if exporting
        && crate::core::rt::options::get_bool(
            &opts,
            &crate::elab::options::name_of(&["backward", "privateInPublic", "warn"]),
            true,
        )
    {
        let s = |t: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
        };
        let msg = MessageData::compose(
            MessageData::compose(
                s("Private declaration `"),
                crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
            ),
            s(
                "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning.",
            ),
        );
        crate::core::rt::log::log_warning(m, msg)?;
    }
    match crate::env::environment::get_module_idx_for_q(&env, n).get() {
        None => Ok(false),
        Some(idx) => {
            let header = crate::env::environment::header(&env);
            if !header.is_module() {
                return Ok(true);
            }
            let import_all = idx
                .to_small()
                .and_then(|i| header.modules().get(i))
                .is_some_and(|mi| mi.to_import().import_all());
            Ok(!import_all)
        }
    }
}

/// `DoElabM` (a reader of the `do` context over `TermElabM`) lifts every `liftMacroM` need from
/// `TermElabM` (for elab-do's `liftMacroM` at `DoElabM`).
impl crate::elab::util::MacroLiftM for lean_types::monad::DoElabM<'_> {
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        self.inner_mut().macro_env()
    }
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options {
        self.inner_mut().macro_options()
    }
    fn macro_curr_namespace(&mut self) -> Name {
        self.inner_mut().macro_curr_namespace()
    }
    fn macro_open_decls(&mut self) -> List<lean_types::lean::data::open_decl::OpenDecl> {
        self.inner_mut().macro_open_decls()
    }
    fn macro_ref(&mut self) -> Syntax {
        self.inner_mut().macro_ref()
    }
    fn macro_curr_macro_scope(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_curr_macro_scope()
    }
    fn macro_quot_context(&mut self) -> Name {
        self.inner_mut().macro_quot_context()
    }
    fn macro_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_rec_depth()
    }
    fn macro_max_rec_depth(&mut self) -> lean_obj::Nat {
        self.inner_mut().macro_max_rec_depth()
    }
    fn next_macro_scope(&mut self) -> lean_obj::Nat {
        self.inner_mut().next_macro_scope()
    }
    fn set_next_macro_scope(&mut self, n: lean_obj::Nat) {
        self.inner_mut().set_next_macro_scope(n)
    }
    fn macro_error_at(&mut self, r: Syntax, msg: MessageData) -> Exception {
        self.inner_mut().macro_error_at(r, msg)
    }
    fn macro_record_extra_mod_use(&mut self, decl_name: Name) -> TermResult<()> {
        self.inner_mut().macro_record_extra_mod_use(decl_name)
    }
    fn macro_trace(&mut self, cls: Name, msg: MessageData) -> TermResult<()> {
        self.inner_mut().macro_trace(cls, msg)
    }
}

/// `Term.withMacroExpansion before after x` at `DoElabM` (`controlAt TermElabM` through the `do`
/// reader): `f` run with `{before, after}` pushed on the term context's macro stack, its info trees
/// under a macro-expansion node.
pub fn with_macro_expansion_in_do<R: lean_obj::Value>(
    m: &mut lean_types::monad::DoElabM<'_>,
    before: Syntax,
    after: Syntax,
    f: impl FnOnce(&mut lean_types::monad::DoElabM<'_>) -> TermResult<R>,
) -> TermResult<R> {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoApi as _, InfoTree, InfoTreeApi as _, MacroExpansionInfo,
        MacroExpansionInfoApi as _,
    };
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
    let (b, a) = (before.clone(), after.clone());
    crate::elab::info_tree::main::with_info_tree_context_with(
        m,
        |m| {
            let tctx = m.inner().ctx().clone();
            let stack = List::cons(MacroStackElem::mk(b, a), tctx.macro_stack().clone());
            let tctx = tctx.with_macro_stack(stack);
            let mut dm = m.map_inner(|term| term.rebind(&tctx));
            f(&mut dm)
        },
        |m, trees| {
            let lctx = m.inner().inner().ctx().lctx().clone();
            let info = Info::of_macro_expansion_info(MacroExpansionInfo::mk(lctx, before, after));
            Ok(InfoTree::node(info, trees))
        },
    )
}

/// `forallBoundedTelescope type maxFVars? k cleanupAnnotations whnfType` in `TermElabM` with a
/// Rust continuation (given the telescope's free variables and body), run under a term layer
/// inside the `MetaM` scope; the term state it leaves is kept, also on error.
pub fn forall_bounded_telescope_with<R>(
    m: &mut TermM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    cleanup: bool,
    whnf_type: bool,
    k: impl FnOnce(&mut TermM<'_>, &[Expr], Expr) -> TermResult<R>,
) -> TermResult<R> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let mut out = None;
    let r = m.inner_mut().forall_telescope_reducing_aux(
        ty,
        max_fvars,
        cleanup,
        whnf_type,
        |meta, xs, body| {
            let (r, s) = lean_obj::monad::Layer::run(&tctx, st0, meta.reborrow(), |term| {
                // One lifetime for both layers (a `TermM`).
                let c = term.ctx();
                k(&mut term.rebind(c), xs, body)
            });
            out = Some(s);
            r
        },
    );
    if let Some(s) = out {
        m.state().set(s);
    }
    r
}

/// `withLocalInstances decls k` in `TermElabM` with a Rust continuation: the declarations of
/// class type as local instances (slean-meta's `withLocalInstancesImp`), `k` run under a term
/// layer inside that scope; the term state it leaves is kept, also on error.
pub fn with_local_instances_with<R>(
    m: &mut TermM<'_>,
    decls: &[lean_types::lean::local_context::LocalDecl],
    k: impl FnOnce(&mut TermM<'_>) -> TermResult<R>,
) -> TermResult<R> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let mut out = None;
    let r = m.inner_mut().with_local_instances(decls, |meta| {
        let (r, s) = lean_obj::monad::Layer::run(&tctx, st0, meta.reborrow(), |term| {
            let c = term.ctx();
            k(&mut term.rebind(c))
        });
        out = Some(s);
        r
    });
    if let Some(s) = out {
        m.state().set(s);
    }
    r
}

/// `mkFreshBinderName` over `Monad m` and `MonadQuotation m` (its `_redArg`):
/// `withFreshMacroScope <| MonadQuotation.addMacroScope `x`, built from the dictionaries as the
/// compiled code builds it (`getContext >>= fun mainModule => getCurrMacroScope >>= fun scp =>
/// pure (addMacroScope mainModule `x scp)`).
#[lean_obj::lean_export("Lean.Elab.Term.mkFreshBinderName._redArg")]
pub fn mk_fresh_binder_name_red_arg(inst_monad: Obj, inst_quot: Obj) -> Obj {
    use lean_obj::closure::Closure;
    let field = |o: &Obj, i: usize| o.ctor().expect("a structure instance").field(i).clone();
    let to_applicative = field(&inst_monad, 0);
    let to_bind = field(&inst_monad, 1);
    let to_pure = field(&to_applicative, 1);
    let get_curr_macro_scope = field(&inst_quot, 1);
    let get_context = field(&inst_quot, 2);
    let with_fresh_macro_scope = field(&inst_quot, 3);
    let k = Closure::from_fn_with(
        vec![to_pure, to_bind.clone(), get_curr_macro_scope],
        1,
        |caps, args| {
            let main_module = args.into_iter().next().expect("the main module");
            let k2 = Closure::from_fn_with(vec![caps[0].clone(), main_module], 1, |caps, args| {
                let scp =
                    lean_obj::Nat::from_obj(args.into_iter().next().expect("the macro scope"));
                let n = slean_init::core_data::init::prelude::add_macro_scope(
                    Name::from_obj(caps[1].clone()),
                    crate::elab::options::name_of(&["x"]),
                    scp,
                );
                Closure::cast_ref(&caps[0]).apply(vec![Obj::boxed(0), n.into_obj()])
            });
            Closure::cast_ref(&caps[1]).apply(vec![
                Obj::boxed(0),
                Obj::boxed(0),
                caps[2].clone(),
                k2.into_obj(),
            ])
        },
    );
    let act = Closure::cast_ref(&to_bind).apply(vec![
        Obj::boxed(0),
        Obj::boxed(0),
        get_context,
        k.into_obj(),
    ]);
    Closure::cast_ref(&with_fresh_macro_scope).apply(vec![Obj::boxed(0), act])
}

/// `mkFreshIdent ref canonical` over `Monad m` and `MonadQuotation m` (its `_redArg`):
/// `return mkIdentFrom ref (← mkFreshBinderName) canonical`.
#[lean_obj::lean_export("Lean.Elab.Term.mkFreshIdent._redArg", boxed)]
pub fn mk_fresh_ident_red_arg(inst_monad: Obj, inst_quot: Obj, r: Obj, canonical: u8) -> Obj {
    use lean_obj::closure::Closure;
    let field = |o: &Obj, i: usize| o.ctor().expect("a structure instance").field(i).clone();
    let to_applicative = field(&inst_monad, 0);
    let to_bind = field(&inst_monad, 1);
    let to_pure = field(&to_applicative, 1);
    let name = mk_fresh_binder_name_red_arg(inst_monad, inst_quot);
    let k = Closure::from_fn_with(
        vec![r, Obj::boxed(canonical as usize), to_pure],
        1,
        |caps, args| {
            let n = Name::from_obj(args.into_iter().next().expect("the fresh name"));
            let canonical = caps[1].unbox() == Some(1);
            let id = slean_init::core_data::init::meta::defs::mk_ident_from(
                Syntax::cast_ref(&caps[0]),
                n,
                canonical,
            );
            Closure::cast_ref(&caps[2]).apply(vec![Obj::boxed(0), id.into_obj()])
        },
    );
    Closure::cast_ref(&to_bind).apply(vec![Obj::boxed(0), Obj::boxed(0), name, k.into_obj()])
}

/// `instInhabitedTermElabM`'s `default := throw default` (its `_redArg._lam_0`): the captured
/// default exception, thrown.
#[lean_obj::lean_export(
    "Lean.Elab.Term.instInhabitedTermElabM._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn inst_inhabited_term_elab_m_lam_0(_m: &mut TermM<'_>, ex: Obj) -> TermResult<Obj> {
    Err(Exception::from_obj(ex))
}

/// `useTraceSynthMsg`'s lazy message (its `_lam_2`): nothing when `trace.Meta.synthInstance` is
/// on in the context's options, otherwise the hint to set it.
#[lean_obj::lean_export("Lean.Elab.Term.useTraceSynthMsg._lam_2", world, boxed)]
pub fn use_trace_synth_msg_lam_2(ctx: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::data::pp_context::PPContextApi as _;
    let ctx = lean_types::lean::data::pp_context::PPContext::cast_ref(ctx);
    let name = crate::elab::options::name_of(&["trace", "Meta", "synthInstance"]);
    if crate::core::rt::options::get_bool(ctx.opts(), &name, false) {
        return crate::lean_globals::lean::message::NIL
            .get()
            .clone()
            .into_obj();
    }
    let s = format!(
        "Type class instance resolution failures can be inspected with the `set_option {} true` command.",
        slean_init::core_data::init::data::to_string::name::name_to_string(name, true).as_str()
    );
    let msg = crate::data::vocab::message::message_of_format(Format::text(LString::new(&s)));
    crate::data::vocab::message::message_hint_prime(msg).into_obj()
}

/// `MessageData.lazy`'s default `hasSyntheticSorry := fun _ => false` (`useTraceSynthMsg._lam_1`).
#[lean_obj::lean_export("Lean.Elab.Term.useTraceSynthMsg._lam_1", boxed)]
pub fn use_trace_synth_msg_lam_1(_mctx: &Obj) -> u8 {
    0
}

/// `MessageData.lazy`'s default `onMissingContext` (`useTraceSynthMsg._lam_0`): the message
/// "(invalid MessageData.lazy, missing context)".
#[lean_obj::lean_export("Lean.Elab.Term.useTraceSynthMsg._lam_0", world, boxed)]
pub fn use_trace_synth_msg_lam_0(_unit: Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(
        "(invalid MessageData.lazy, missing context)",
    )))
    .into_obj()
}

/// `mkFreshBinderName` (its erased monad dropped): [`mk_fresh_binder_name_red_arg`].
#[lean_obj::lean_export("Lean.Elab.Term.mkFreshBinderName", erased = [0])]
pub fn mk_fresh_binder_name(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_quot: lean_types::init::prelude::MonadQuotation<Obj>,
) -> Obj {
    mk_fresh_binder_name_red_arg(inst_monad.into_obj(), inst_quot.into_obj())
}

/// `mkFreshIdent ref canonical` (its erased monad dropped): [`mk_fresh_ident_red_arg`].
#[lean_obj::lean_export("Lean.Elab.Term.mkFreshIdent", erased = [0], boxed)]
pub fn mk_fresh_ident(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_quot: lean_types::init::prelude::MonadQuotation<Obj>,
    r: Syntax,
    canonical: bool,
) -> Obj {
    mk_fresh_ident_red_arg(
        inst_monad.into_obj(),
        inst_quot.into_obj(),
        r.into_obj(),
        canonical as u8,
    )
}

/// `Lean.throwError` specialized in `throwErrorIfErrors` (`TermElabM`; hand-written Rust in other
/// modules calls the symbol): [`throw_error`].
#[lean_obj::lean_export(
    "Lean.throwError._at_.Lean.Elab.Term.throwErrorIfErrors.spec_0._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn throw_error_if_errors_spec(m: &mut TermM<'_>, msg: Obj) -> TermResult<Obj> {
    throw_error(m, MessageData::from_obj(msg))
}

/// `profileitM Exception category opts x decl` in `TermElabM`: `x` (a `TermElabM` action, an
/// object) timed under `category` when the profiler is on (slean_meta's `profileit_meta`, with
/// `x` run in a term layer over its `MetaM` and the term state carried through); with the
/// profiler off, `x` runs directly.
pub fn profileit_term(
    m: &mut TermM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    x: Obj,
    decl: Name,
) -> TermResult<Obj> {
    if !crate::meta::imports::get_profiler(opts) {
        return Closure::cast_ref(&x)
            .call(m, vec![])
            .map_err(Exception::from_obj);
    }
    let tctx = m.ctx().clone();
    let st0 = m.with_state(|s| s.clone());
    let out: std::rc::Rc<
        std::cell::RefCell<Option<lean_types::lean::elab::term::term_elab_m::TermState>>,
    > = Default::default();
    let out2 = out.clone();
    let r = crate::meta::imports::profileit_meta::<Obj>(
        m.inner_mut(),
        category,
        opts,
        decl,
        move |meta| {
            let mut s = None;
            let r = run_term_cont(meta, &tctx, st0.clone(), &x, vec![], &mut s);
            *out2.borrow_mut() = s;
            r.map(Some)
        },
    );
    if let Some(s) = out.borrow_mut().take() {
        m.state().set(s);
    }
    r.map(|o| o.unwrap_or_else(|| Obj::boxed(0)))
}

/// `localDeclDependsOn localDecl fvarId generalizeNondepLet` in `TermElabM` (Lean/MetavarContext.lean),
/// on the state's metavariable context (`crate::meta::depends_on`).
pub fn local_decl_depends_on(
    m: &mut TermM<'_>,
    decl: lean_types::lean::local_context::LocalDecl,
    fvar_id: lean_types::lean::expr::FVarId,
    generalize_nondep_let: bool,
) -> TermResult<bool> {
    Ok(crate::meta::depends_on::local_decl_depends_on(
        m.inner_mut(),
        &decl,
        &fvar_id,
        generalize_nondep_let,
    ))
}

/// `resolveLocalName n` at `TermElabM` (Lean/ResolveName.lean), monomorphic: the local declaration
/// `n` (or a prefix of it, the rest as field projections) names, searching the local context
/// backwards. Auxiliary declarations of recursive definitions match by their full names first
/// (`matchAuxRecDecl?`), exactly by user name second; once a prefix resolves to a global
/// declaration, auxiliary declarations are skipped for longer projection chains.

pub fn resolve_local_name(
    m: &mut TermM<'_>,
    n: Name,
) -> TermResult<LOption<lean_types::Prod<Expr, List<LString>>>> {
    // v4.37 rewrote `resolveLocalName` (Lean/ResolveName.lean: longest prefix first, the most
    // recent local wins, auxiliary declarations compete with globals): Lean's compiled one there.

    crate::env::resolve_name::direct::resolve_local_name(m, n)
}

mod term_monad_paps {
    lean_obj::import! {
        pub pap fn pure() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed" / 9;
        pub pap fn bind() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed" / 11;
        pub pap fn add_error_context(
            options_meta: lean_obj::Obj,
            monad: lean_obj::Obj,
            options_term: lean_obj::Obj,
        ) -> lean_obj::closure::Closure =
            "l_Lean_Elab_Term_instAddErrorMessageContextTermElabM___lam__0___boxed" / 12;
        pub pap fn state_ref_t_lift(w: lean_obj::Obj, s: lean_obj::Obj, m: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_StateRefT_x27_lift___boxed" / 6;
    }

    lean_obj::import! {
        pub pap fn reader_t_lift() -> lean_obj::closure::Closure =
            "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
    }
}

/// `instance : Monad TermElabM := let i : Monad TermElabM := inferInstance; { pure := i.pure, bind
/// := i.bind }` (Lean/Elab/Term/TermElabM.lean): the ReaderT-over-StateRefT instance over MetaM's
/// (Init's compiled builders), its `pure` and `bind` the exported `_lam_0`/`_lam_1`.
#[lean_obj::lean_export(
    "Lean.Elab.Term.instMonadTermElabM",
    module = "Lean.Elab.Term.TermElabM"
)]
pub fn inst_monad_term_elab_m() -> lean_types::init::prelude::Monad<Obj> {
    use lean_types::init::prelude::{Applicative, ApplicativeApi as _, Monad, MonadApi as _};
    let meta = crate::lean_globals::lean::meta::basic::INST_MONAD_META_M
        .get()
        .clone();
    let inner = slean_init::system::init::control::state_ref::inst_monad(meta);
    let i = slean_init::core_data::init::prelude::reader_t_inst_monad(inner);
    let app: Applicative<Obj> = i.to_applicative().clone();
    let app = app.with_to_pure(lean_types::init::prelude::Pure::from_obj(
        term_monad_paps::pure().into_obj(),
    ));
    Monad::mk(
        app,
        lean_types::init::prelude::Bind::from_obj(term_monad_paps::bind().into_obj()),
    )
}

/// `instance : Monad TermElabM`'s `pure` (`instMonadTermElabM._lam_0`): `EST.Out.ok a`.
#[lean_obj::lean_export("Lean.Elab.Term.instMonadTermElabM._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_term_elab_m_pure(
    a: Obj,
    _ctx: &Obj,
    _sref: &Obj,
    _mctx: &Obj,
    _msref: &Obj,
    _cctx: &Obj,
    _csref: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Ok(a))
}

/// `instance : Monad TermElabM`'s `bind` (`instMonadTermElabM._lam_1`): `x` run with the six
/// contexts, then `f a` on its value; an exception passes through.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.instMonadTermElabM._lam_1", erased = [0, 1], world, boxed)]
pub fn inst_monad_term_elab_m_bind(
    x: Obj,
    f: Obj,
    ctx: &Obj,
    sref: &Obj,
    mctx: &Obj,
    msref: &Obj,
    cctx: &Obj,
    csref: &Obj,
) -> Obj {
    let args = |v: Option<Obj>| {
        let mut a: Vec<Obj> = v.into_iter().collect();
        a.extend([
            ctx.clone(),
            sref.clone(),
            mctx.clone(),
            msref.clone(),
            cctx.clone(),
            csref.clone(),
            Obj::boxed(0),
        ]);
        a
    };
    let r = lean_obj::closure::Closure::from_obj(x).apply(args(None));
    match lean_obj::closure::decode_est_out(r) {
        Ok(a) => lean_obj::closure::Closure::from_obj(f).apply(args(Some(a))),
        Err(e) => lean_obj::closure::est_out(Err(e)),
    }
}

/// TermElabM's `MonadOptions`, as `inferInstance` finds it: MetaM's lifted twice
/// (`instMonadOptionsOfMonadLift`), through StateRefT's and ReaderT's `MonadLift`.
fn monad_options_term_elab_m() -> lean_types::lean::data::options::MonadOptions<Obj> {
    let erased = || Obj::boxed(0);
    let meta = crate::meta::inst_globals::monad_options_meta_m();
    let lift1 = lean_types::init::prelude::MonadLift::from_obj(
        term_monad_paps::state_ref_t_lift(erased(), erased(), erased()).into_obj(),
    );
    let mid = crate::data::data::options::inst_monad_options_of_monad_lift(lift1, meta);
    let lift2 =
        lean_types::init::prelude::MonadLift::from_obj(term_monad_paps::reader_t_lift().into_obj());
    crate::data::data::options::inst_monad_options_of_monad_lift(lift2, mid)
}

/// `instance : AddErrorMessageContext TermElabM` (Lean/Elab/Term/TermElabM.lean): its one field,
/// `add`, the exported `_lam_0` over the dictionaries its compiled body captures (MetaM's
/// `MonadOptions`, TermElabM's `Monad` and `MonadOptions`).
#[lean_obj::lean_export(
    "Lean.Elab.Term.instAddErrorMessageContextTermElabM",
    module = "Lean.Elab.Term.TermElabM"
)]
pub fn inst_add_error_message_context_term_elab_m() -> Obj {
    term_monad_paps::add_error_context(
        crate::meta::inst_globals::monad_options_meta_m().into_obj(),
        inst_monad_term_elab_m().into_obj(),
        monad_options_term_elab_m().into_obj(),
    )
    .into_obj()
}

/// `instAddErrorMessageContextTermElabM`'s `add ref msg` (`_lam_0`): the handle's own
/// ([`LogM::add_error_message_context`](crate::core::rt::log::LogM)); the captured dictionaries are
/// TermElabM's own instances, which it uses directly.
#[lean_obj::lean_export(
    "Lean.Elab.Term.instAddErrorMessageContextTermElabM._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn inst_add_error_message_context_add(
    m: &mut TermM<'_>,
    _options_meta: Obj,
    _monad: Obj,
    _options_term: Obj,
    r: &Obj,
    msg: Obj,
) -> TermResult<lean_types::Prod<Syntax, MessageData>> {
    use crate::core::rt::log::LogM as _;
    use lean_types::ProdApi as _;
    let (r, msg) =
        m.add_error_message_context(Syntax::from_obj(r.clone()), MessageData::from_obj(msg))?;
    Ok(lean_types::Prod::new(r, msg))
}

/// `instance : ToSnapshotTree TacticFinishedSnapshot`'s `(·.transform)` on a `moreSnaps` task
/// (`_lam_0`, Lean/Elab/Term/TermElabM.lean): `SnapshotTask.transformWith x f trans`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.instToSnapshotTreeTacticFinishedSnapshot._lam_0",
    boxed
)]
pub fn inst_to_snapshot_tree_tactic_finished_snapshot_lam_0(f: Obj, x: Obj, trans: &Obj) -> Obj {
    crate::elab::language::basic::transform_with(
        lean_types::lean::language::basic::SnapshotTask::<Obj>::from_obj(x),
        f,
        lean_types::lean::language::basic::SnapshotTreeTransform::cast_ref(trans),
    )
}

/// `instance : ToSnapshotTree TacticFinishedSnapshot`'s `toSnapshotTreeM s` (`_lam_1`):
/// `⟨← Snapshot.transform s.toSnapshot, ← s.moreSnaps.mapM (·.transform)⟩` in `ReaderT
/// SnapshotTreeTransform Id` (`f` is `_lam_0`'s closure; the monad dictionary is `Id`'s, so the
/// `mapM` is each task's transform in order).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.instToSnapshotTreeTacticFinishedSnapshot._lam_1",
    boxed
)]
pub fn inst_to_snapshot_tree_tactic_finished_snapshot_lam_1(
    _monad: Obj,
    f: Obj,
    s: Obj,
    trans: &Obj,
) -> Obj {
    let fields = s.ctor().expect("a TacticFinishedSnapshot");
    let element = crate::elab::language::basic::snapshot_transform(
        lean_types::lean::language::basic::Snapshot::from_obj(fields.field(0).clone()),
        lean_types::lean::language::basic::SnapshotTreeTransform::cast_ref(trans),
    );
    let f = Closure::cast_ref(&f);
    let children: Vec<Obj> = LArray::<Obj>::cast_ref(fields.field(2))
        .iter()
        .map(|t| f.apply2(t.clone(), trans.clone()))
        .collect();
    Obj::new_ctor(0, [element, LArray::from_vec(children).into_obj()], 0).finish()
}

/// `Term.withRestoreOrSaveFull reusableResult? tacSnap? act` (Lean/Elab/Term/TermElabM.lean),
/// Meta's and Core's layers inlined (`controlAt MetaM … Meta.withRestoreOrSaveFull`): with a
/// reusable result, its Term state is set (the new tactic snapshot resolved with the old one),
/// then its Meta and Core states and heartbeats, and `act` is skipped; otherwise `act` runs under
/// `tacSnap?` and the full state comes back, the heartbeats `act` used included.
pub fn with_restore_or_save_full<A: Clone>(
    m: &mut TermM<'_>,
    reusable: Option<(A, lean_types::lean::elab::term::term_elab_m::TermSavedState)>,
    tac_snap: LOption<
        lean_types::lean::language::basic::SnapshotBundle<
            lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
    act: impl FnOnce(&mut TermM<'_>) -> TermResult<A>,
) -> TermResult<(A, lean_types::lean::elab::term::term_elab_m::TermSavedState)> {
    use lean_types::lean::core_m::{SavedState as CoreSavedState, SavedStateApi as _};
    use lean_types::lean::elab::term::term_elab_m::{TermSavedState, TermSavedStateApi as _};
    use lean_types::lean::language::basic::{SnapshotBundleApi as _, SyntaxGuardedApi as _};
    use lean_types::lean::meta::basic::{SavedState as MetaSavedState, SavedStateApi as _};
    if let Some((_, state)) = &reusable {
        let elab = state.elab().clone();
        m.state().update(|_| elab);
        if let Some(snap) = tac_snap.get() {
            match snap.old_q().get() {
                None => {
                    // Lean declares `TermElabM`'s `AddErrorMessageContext` after this function.
                    return throw_error(
                        m.inner_mut(),
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new(
                                "withRestoreOrSaveFull: expected old snapshot in `tacSnap?`",
                            ),
                        ),
                    );
                }
                Some(old) => {
                    let v =
                        lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot::from_obj(
                            crate::elab::language::basic::get(
                                lean_types::lean::language::basic::SnapshotTask::<Obj>::from_obj(
                                    old.val().clone().into_obj(),
                                ),
                            ),
                        );
                    let _ = lean_types::externs::init::system::promise::resolve(v, snap.new());
                }
            }
        }
    }
    let ctx = m.ctx().clone().with_tac_snap_q(tac_snap);
    let (a, meta_saved) = m.with_ctx(&ctx, |m| {
        // Meta
        if let Some((_, state)) = &reusable {
            let meta = state.meta().meta().clone();
            m.inner_mut().state().update(|_| meta);
        }
        // Core
        let (a, core_saved) = match &reusable {
            Some((val, state)) => {
                use lean_types::init::prelude::InhabitedApi as _;
                if lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().inner().ctx()) {
                    let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
                        &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
                        LString::new(
                            "PANIC at Lean.Core.withRestoreOrSaveFull Lean.CoreM:598:4: assertion violation: !( __do_lift._@.Lean.CoreM.805701171._hygCtx._hyg.57.0 ).isRecordingDeps\n    ",
                        ),
                    );
                    return Err(crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                        .get()
                        .default()
                        .clone());
                }
                let saved: CoreSavedState = state.meta().core().clone();
                let to_state = saved.to_state().clone();
                m.inner_mut().inner_mut().state().update(|_| to_state);
                let _ = slean_init::system::init::system::io::add_heartbeats(saved.passed_heartbeats());
                (val.clone(), saved)
            }
            None => {
                let start = lean_types::externs::init::system::io::get_num_heartbeats();
                let a = act(m)?;
                let s = m
                    .inner()
                    .inner()
                    .with_state(|s: &lean_types::lean::core_m::State| s.clone());
                let stop = lean_types::externs::init::system::io::get_num_heartbeats();
                (a, CoreSavedState::mk(s, stop.sub(&start)))
            }
        };
        let meta = m
            .inner()
            .with_state(|s: &lean_types::lean::meta::basic::State| s.clone());
        Ok((a, MetaSavedState::mk(core_saved, meta)))
    })?;
    let elab = m.with_state(|s| s.clone());
    Ok((a, TermSavedState::mk(meta_saved, elab)))
}

mod tactic_parsed_snapshot_imports {
    lean_obj::import! {
        /// `instToSnapshotTreeTacticParsedSnapshot.go` as the closure `SnapshotTask.transform`
        /// maps each task with (its `_spec_0`).
        pub pap fn go() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Tactic_instToSnapshotTreeTacticParsedSnapshot_go___boxed" / 2;
    }
    lean_obj::global! {
        /// `instToSnapshotTreeTacticFinishedSnapshot` (its `toSnapshotTreeM`).
        pub static INST_TO_SNAPSHOT_TREE_TACTIC_FINISHED_SNAPSHOT: lean_obj::Obj =
            "l_Lean_Elab_Tactic_instToSnapshotTreeTacticFinishedSnapshot";
    }
}

/// `instance : ToSnapshotTree TacticParsedSnapshot`'s `go s` (Lean/Elab/Term/TermElabM.lean),
/// in `ReaderT SnapshotTreeTransform Id` (`trans` the reader): the inner snapshot's tree under
/// `trans` composed with `s.transformed.transform` (its node transformed, its `inner?` task through
/// `go` and its `finished` task through `TacticFinishedSnapshot`'s instance), then `s.next`'s tasks
/// through `go` under `trans` itself.
#[lean_obj::lean_export("Lean.Elab.Tactic.instToSnapshotTreeTacticParsedSnapshot.go", boxed)]
pub fn inst_to_snapshot_tree_tactic_parsed_snapshot_go(
    s: lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
    trans: &lean_types::lean::language::basic::SnapshotTreeTransform,
) -> Obj {
    use crate::elab::language::basic::{compose, snapshot_transform, transform_with};
    use lean_types::lean::language::basic::{SnapshotTask, SnapshotTreeTransform};
    let s = s.into_obj();
    let fields = s.ctor().expect("a TacticParsedSnapshot");
    let transformed = fields.field(0).ctor().expect("a TransformedSnap");
    let raw = transformed
        .field(0)
        .ctor()
        .expect("a TacticParsedSnapshotInner");
    // `withReader (·.compose s.transformed.transform)`
    let inner_trans = compose(
        trans.clone(),
        SnapshotTreeTransform::cast_ref(transformed.field(1)),
    );
    let element = snapshot_transform(
        lean_types::lean::language::basic::Snapshot::from_obj(raw.field(0).clone()),
        &inner_trans,
    );
    let go = || tactic_parsed_snapshot_imports::go().into_obj();
    let mut children: Vec<Obj> = Vec::new();
    // `inner?.toArray.map (·.transform)`
    if let Some(t) = raw.field(2).ctor().map(|c| c.field(0).clone()) {
        children.push(transform_with(
            SnapshotTask::from_obj(t),
            go(),
            &inner_trans,
        ));
    }
    // `finished.transform`
    children.push(transform_with(
        SnapshotTask::from_obj(raw.field(3).clone()),
        tactic_parsed_snapshot_imports::INST_TO_SNAPSHOT_TREE_TACTIC_FINISHED_SNAPSHOT
            .get()
            .clone(),
        &inner_trans,
    ));
    // `s.next.mapM (·.transform)`, under `trans`
    for t in LArray::<Obj>::cast_ref(fields.field(1)).iter() {
        children.push(transform_with(
            SnapshotTask::from_obj(t.clone()),
            go(),
            trans,
        ));
    }
    Obj::new_ctor(0, [element, LArray::from_vec(children).into_obj()], 0).finish()
}

/// `instance : Inhabited (TermElabM α) where default := throw default`, its `_redArg`: the action
/// throwing `default : Exception` (`_lam_0` over it).
#[lean_obj::lean_export("Lean.Elab.Term.instInhabitedTermElabM._redArg", world, boxed)]
pub fn inst_inhabited_term_elab_m_red_arg() -> Obj {
    lean_obj::import! {
        pap fn throw_default(ex: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Elab_Term_instInhabitedTermElabM___redArg___lam__0___boxed" / 8;
    }
    // `default : Exception` = `.error .missing default`
    let ex = Obj::new_ctor(
        0,
        [
            Obj::boxed(0),
            crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
                .get()
                .clone()
                .into_obj(),
        ],
        0,
    )
    .finish();
    throw_default(ex).into_obj()
}

/// `instInhabitedTermElabM α` (`α` erased): [`inst_inhabited_term_elab_m_red_arg`] as the `Inhabited` instance.
#[lean_obj::lean_export("Lean.Elab.Term.instInhabitedTermElabM", erased = [0])]
pub fn inst_inhabited_term_elab_m() -> lean_types::init::prelude::Inhabited<Obj> {
    lean_types::init::prelude::Inhabited::from_obj(inst_inhabited_term_elab_m_red_arg())
}

/// `levelNames.elem n` in `levelMVarToParam` (its `List.elem` specialization at `Name`).
#[lean_obj::lean_export("List.elem._at_.Lean.Elab.Term.levelMVarToParam.spec_0", boxed)]
pub fn level_names_elem(n: &Obj, level_names: &Obj) -> u8 {
    let n = Name::cast_ref(n);
    List::<Name>::cast_ref(level_names).iter().any(|m| m == n) as u8
}

/// [`with_auto_bound_implicit`] at the result's view, for Rust callers holding typed views (spec 016: Rust callers call it directly; the export keeps the `Obj` signature).
pub fn with_auto_bound_implicit_as<T: Value>(m: &mut TermM<'_>, k: Obj) -> TermResult<T> {
    with_auto_bound_implicit(m, k).map(T::from_obj)
}

/// [`with_auto_bound_implicit_forbidden_pred`] at the result's view (spec 016).
pub fn with_auto_bound_implicit_forbidden_pred_as<T: Value>(
    m: &mut TermM<'_>,
    p: Obj,
    x: Obj,
) -> TermResult<T> {
    with_auto_bound_implicit_forbidden_pred(m, p, x).map(T::from_obj)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg";
        fn f_l_lean_language_instinhabitedsnapshottask_default_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_instInhabitedSnapshotTask_default___redArg";
        fn f_l_lean_messagedata_lazy(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_MessageData_lazy";
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_parser_andthen(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_andthen";
        fn f_l_lean_parser_leadingnode(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_leadingNode";
        fn f_l_lean_parser_mkantiquot(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: u8, a3: u8) -> lean_obj::Obj = "l_Lean_Parser_mkAntiquot";
        fn f_l_lean_parser_symbol(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_symbol";
        fn f_l_lean_parser_withantiquot(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_withAntiquot";
        fn f_l_lean_parser_withcache(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_withCache";
        fn f_l_readert_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_ReaderT_instMonad___redArg";
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lean_elab_tactic_insttosnapshottreetacticfinishedsnapshot_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instToSnapshotTreeTacticFinishedSnapshot___lam__0___boxed" / 3;
        pap fn p_l_lean_elab_tactic_insttosnapshottreetacticfinishedsnapshot_lam_1_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instToSnapshotTreeTacticFinishedSnapshot___lam__1___boxed" / 4;
        pap fn p_l_lean_elab_tactic_insttosnapshottreetacticparsedsnapshot_go_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instToSnapshotTreeTacticParsedSnapshot_go___boxed" / 2;
        pap fn p_l_lean_elab_term_usetracesynthmsg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_useTraceSynthMsg___lam__0___boxed" / 2;
        pap fn p_l_lean_elab_term_usetracesynthmsg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_useTraceSynthMsg___lam__1___boxed" / 1;
        pap fn p_l_lean_elab_term_usetracesynthmsg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_useTraceSynthMsg___lam__2___boxed" / 2;
        pap fn p_l_lean_language_snapshottree_transform_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Language_SnapshotTree_transform___boxed" / 2;
        pap fn p_l_readert_instmonadfunctor_redarg_lam_0_0() -> lean_obj::closure::Closure = "l_ReaderT_instMonadFunctor___redArg___lam__0" / 4;
        pap fn p_l_readert_instmonadlift_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
        pap fn p_l_statereft_x27_instmonadfunctor_aux_1_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_instMonadFunctor___aux__1___boxed" / 7;
        pap fn p_l_statereft_x27_lift_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_lift___boxed" / 6;
    }
    lean_obj::global! {
        pub static G_L_LEAN_CORE_INSTMONADQUOTATIONCOREM: lean_obj::Obj = "l_Lean_Core_instMonadQuotationCoreM";
        pub static G_L_LEAN_LANGUAGE_INSTINHABITEDSNAPSHOTTREETRANSFORM_DEFAULT: lean_obj::Obj = "l_Lean_Language_instInhabitedSnapshotTreeTransform_default";
        pub static G_L_LEAN_LANGUAGE_SNAPSHOT_INSTINHABITEDDIAGNOSTICS_DEFAULT: lean_obj::Obj = "l_Lean_Language_Snapshot_instInhabitedDiagnostics_default";
        pub static G_L_LEAN_PARSER_NUMLIT: lean_obj::Obj = "l_Lean_Parser_numLit";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instInhabitedTacticFinishedSnapshot", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_tactic_instinhabitedtacticfinishedsnapshot "Lean.Elab.Tactic.instInhabitedTacticFinishedSnapshot" = {
        let _x_1 = nat(0);
        let v514_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v514_x_2 = boxed(0);
        let v514_x_3 = c_l_lean_elab_tactic_instinhabitedtacticfinishedsnapshot_closed_4();
        ctor(0, [v514_x_3.clone(), v514_x_2.clone(), v514_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_instinhabitedtacticfinishedsnapshot_closed_4 "Lean.Elab.Tactic.instInhabitedTacticFinishedSnapshot._closed_4" = {
        let x_1 = 0u8;
        let v511_x_1 = 5usize;
        let v511_x_2 = nat(0);
        let _x_3 = nat(32);
        let v511_x_4 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let _x_1 = nat(32);
        let v510_x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v511_x_5 = ctor(0, [v510_x_2.clone()], 0).finish();
        let v512_x_1 = ctor(0, [v511_x_5.clone(), v511_x_4.clone(), v511_x_2.clone(), v511_x_2.clone()], 8).usize(0, v511_x_1).finish();
        let v512_x_2 = 0u64;
        let x_2 = ctor(0, [v512_x_1.clone()], 8).u64(0, v512_x_2).finish();
        let x_3 = boxed(0);
        let x_4 = G_L_LEAN_LANGUAGE_SNAPSHOT_INSTINHABITEDDIAGNOSTICS_DEFAULT.get().clone();
        let x_5 = s("");
        ctor(0, [x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instInhabitedTacticParsedSnapshot", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_tactic_instinhabitedtacticparsedsnapshot "Lean.Elab.Tactic.instInhabitedTacticParsedSnapshot" = {
        c_l_lean_elab_tactic_instinhabitedtacticparsedsnapshot_default()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instInhabitedTacticParsedSnapshot.default", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_tactic_instinhabitedtacticparsedsnapshot_default "Lean.Elab.Tactic.instInhabitedTacticParsedSnapshot.default" = {
        let _x_1 = nat(0);
        let v518_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v516_x_1 = G_L_LEAN_LANGUAGE_INSTINHABITEDSNAPSHOTTREETRANSFORM_DEFAULT.get().clone();
        let v519_x_1 = c_l_lean_elab_tactic_instinhabitedtacticfinishedsnapshot();
        let v515_x_1 = f_l_lean_language_instinhabitedsnapshottask_default_redarg(v519_x_1.clone());
        let v515_x_2 = boxed(0);
        let v515_x_3 = boxed(0);
        let v515_x_4 = c_l_lean_elab_tactic_instinhabitedtacticfinishedsnapshot_closed_4();
        let v516_x_2 = ctor(0, [v515_x_4.clone(), v515_x_3.clone(), v515_x_2.clone(), v515_x_1.clone()], 0).finish();
        let v518_x_2 = ctor(0, [v516_x_2.clone(), v516_x_1.clone()], 0).finish();
        ctor(0, [v518_x_2.clone(), v518_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instToSnapshotTreeTacticFinishedSnapshot", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_tactic_insttosnapshottreetacticfinishedsnapshot "Lean.Elab.Tactic.instToSnapshotTreeTacticFinishedSnapshot" = {
        let v534_x_1 = obj(p_l_lean_language_snapshottree_transform_boxed_0());
        let v535_x_1 = obj(p_l_lean_elab_tactic_insttosnapshottreetacticfinishedsnapshot_lam_0_boxed_1(v534_x_1.clone()));
        let v543_x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v542_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v542_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v542_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v542_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v541_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v541_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v542_x_5 = ctor(0, [v541_x_2.clone(), v541_x_1.clone()], 0).finish();
        let v543_x_2 = ctor(0, [v542_x_5.clone(), v542_x_4.clone(), v542_x_3.clone(), v542_x_2.clone(), v542_x_1.clone()], 0).finish();
        let v532_x_1 = ctor(0, [v543_x_2.clone(), v543_x_1.clone()], 0).finish();
        let v535_x_2 = f_l_readert_instmonad_redarg(v532_x_1.clone());
        obj(p_l_lean_elab_tactic_insttosnapshottreetacticfinishedsnapshot_lam_1_boxed_2(v535_x_2.clone(), v535_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instToSnapshotTreeTacticParsedSnapshot", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_tactic_insttosnapshottreetacticparsedsnapshot "Lean.Elab.Tactic.instToSnapshotTreeTacticParsedSnapshot" = {
        obj(p_l_lean_elab_tactic_insttosnapshottreetacticparsedsnapshot_go_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.2377040249._hygCtx._hyg.9", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_term_instimpl_00_x40_lean_elab_term_termelabm_2377040249_hygctx_hyg_9 "Lean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.2377040249._hygCtx._hyg.9" = {
        let v563_x_1 = s("CoeExpansionTrace");
        let v563_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_12();
        let v563_x_3 = c_l_lean_elab_term_withouttacticincrementality_redarg_lam_2_closed_1();
        let v563_x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        f_l_lean_name_mkstr4(v563_x_4.clone(), v563_x_3.clone(), v563_x_2.clone(), v563_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.4118479936._hygCtx._hyg.9", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_term_instimpl_00_x40_lean_elab_term_termelabm_4118479936_hygctx_hyg_9 "Lean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.4118479936._hygCtx._hyg.9" = {
        let v564_x_1 = s("BodyInfo");
        let v564_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_12();
        let v564_x_3 = c_l_lean_elab_term_withouttacticincrementality_redarg_lam_2_closed_1();
        let v564_x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        f_l_lean_name_mkstr4(v564_x_4.clone(), v564_x_3.clone(), v564_x_2.clone(), v564_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.instMonadMacroAdapterTermElabM", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_term_instmonadmacroadaptertermelabm "Lean.Elab.Term.instMonadMacroAdapterTermElabM" = {
        let v585_x_1 = G_L_LEAN_CORE_INSTMONADQUOTATIONCOREM.get().clone();
        let v585_x_2 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_1();
        let v585_x_3 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_15();
        let v586_x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v585_x_3.clone(), v585_x_2.clone(), v585_x_1.clone());
        let v586_x_2 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_0();
        let v586_x_3 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_14();
        let v587_x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v586_x_3.clone(), v586_x_2.clone(), v586_x_1.clone());
        let v587_x_2 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_1();
        let v587_x_3 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_15();
        let v588_x_1 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v587_x_3.clone(), v587_x_2.clone(), v587_x_1.clone());
        let v588_x_2 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_0();
        let v588_x_3 = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_14();
        let v567_x_3 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(v588_x_3.clone(), v588_x_2.clone(), v588_x_1.clone());
        // `inferInstance`: Core's adapter (`Lean.Elab.instMonadMacroAdapterCoreM`) lifted through
        // `MetaM`'s and then `TermElabM`'s `StateRefT'` and `ReaderT` layers.
        let reader_lift = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_0();
        let state_lift = c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_1();
        crate::elab::util::lift_monad_macro_adapter(
            crate::elab::util::lean_consts::c_l_lean_elab_instmonadmacroadaptercorem(),
            &[state_lift.clone(), reader_lift.clone(), state_lift, reader_lift],
            v567_x_3,
        )
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.instTypeNameBodyInfo", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_term_insttypenamebodyinfo "Lean.Elab.Term.instTypeNameBodyInfo" = { c_l_lean_elab_term_instimpl_00_x40_lean_elab_term_termelabm_4118479936_hygctx_hyg_9() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.instTypeNameCoeExpansionTrace", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_term_insttypenamecoeexpansiontrace "Lean.Elab.Term.instTypeNameCoeExpansionTrace" = {
        c_l_lean_elab_term_instimpl_00_x40_lean_elab_term_termelabm_2377040249_hygctx_hyg_9()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.useTraceSynthMsg", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_term_usetracesynthmsg "Lean.Elab.Term.useTraceSynthMsg" = {
        let v582_x_1 = obj(p_l_lean_elab_term_usetracesynthmsg_lam_0_boxed_0());
        let v582_x_2 = obj(p_l_lean_elab_term_usetracesynthmsg_lam_1_boxed_0());
        let v582_x_3 = obj(p_l_lean_elab_term_usetracesynthmsg_lam_2_boxed_0());
        f_l_lean_messagedata_lazy(v582_x_3.clone(), v582_x_2.clone(), v582_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_withouttacticincrementality_redarg_lam_2_closed_1 "Lean.Elab.Term.withoutTacticIncrementality._redArg._lam_2._closed_1" = { s("Elab") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_0 "Lean.Elab.Term.withRestoreOrSaveFull._redArg._closed_0" = { obj(p_l_readert_instmonadlift_redarg_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_1 "Lean.Elab.Term.withRestoreOrSaveFull._redArg._closed_1" = {
        obj(p_l_statereft_x27_lift_boxed_3(boxed(0), boxed(0), boxed(0)))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_14 "Lean.Elab.Term.withRestoreOrSaveFull._redArg._closed_14" = { obj(p_l_readert_instmonadfunctor_redarg_lam_0_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_withrestoreorsavefull_redarg_closed_15 "Lean.Elab.Term.withRestoreOrSaveFull._redArg._closed_15" = {
        obj(p_l_statereft_x27_instmonadfunctor_aux_1_boxed_3(boxed(0), boxed(0), boxed(0)))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_elab_term_wrapasyncassnapshot_auto_1 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1" = {
        let v605_x_1 = boxed(0);
        let v604_x_1 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_25();
        let v605_x_2 = f_l_lean_name_mkstr1(v604_x_1.clone());
        let v603_x_1 = nat(8);
        let v603_x_2 = nat(0);
        let v603_x_3 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_25();
        let v605_x_3 = ctor(0, [v603_x_3.clone(), v603_x_2.clone(), v603_x_1.clone()], 0).finish();
        let v605_x_4 = boxed(2);
        let v606_x_1 = ctor(3, [v605_x_4.clone(), v605_x_3.clone(), v605_x_2.clone(), v605_x_1.clone()], 0).finish();
        let v601_x_1 = s(".");
        let v602_x_1 = f_l_lean_mkatom(v601_x_1.clone());
        let v596_x_1 = s("decl_name%");
        let v597_x_1 = f_l_lean_mkatom(v596_x_1.clone());
        let v597_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_5();
        let v598_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v597_x_2.clone()).push(v597_x_1.clone()));
        let v594_x_1 = s("declName");
        let v594_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_12();
        let v594_x_3 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_1();
        let v594_x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        let v598_x_2 = f_l_lean_name_mkstr4(v594_x_4.clone(), v594_x_3.clone(), v594_x_2.clone(), v594_x_1.clone());
        let v598_x_3 = boxed(2);
        let v599_x_1 = ctor(1, [v598_x_3.clone(), v598_x_2.clone(), v598_x_1.clone()], 0).finish();
        let v599_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_5();
        let v602_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v599_x_2.clone()).push(v599_x_1.clone()));
        let v606_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v602_x_2.clone()).push(v602_x_1.clone()));
        let v608_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v606_x_2.clone()).push(v606_x_1.clone()));
        let v592_x_1 = s("proj");
        let v592_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_12();
        let v592_x_3 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_1();
        let v592_x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        let v608_x_2 = f_l_lean_name_mkstr4(v592_x_4.clone(), v592_x_3.clone(), v592_x_2.clone(), v592_x_1.clone());
        let v608_x_3 = boxed(2);
        let v609_x_1 = ctor(1, [v608_x_3.clone(), v608_x_2.clone(), v608_x_1.clone()], 0).finish();
        let v589_x_1 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_8();
        let v590_x_1 = f_l_lean_mkatom(v589_x_1.clone());
        let v590_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_5();
        let v609_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v590_x_2.clone()).push(v590_x_1.clone()));
        let v610_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v609_x_2.clone()).push(v609_x_1.clone()));
        let v620_x_1 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_8();
        let v620_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_2();
        let v620_x_3 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_1();
        let v620_x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        let v610_x_2 = f_l_lean_name_mkstr4(v620_x_4.clone(), v620_x_3.clone(), v620_x_2.clone(), v620_x_1.clone());
        let v610_x_3 = boxed(2);
        let v611_x_1 = ctor(1, [v610_x_3.clone(), v610_x_2.clone(), v610_x_1.clone()], 0).finish();
        let v611_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_5();
        let v612_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v611_x_2.clone()).push(v611_x_1.clone()));
        let v584_x_1 = s("null");
        let v612_x_2 = f_l_lean_name_mkstr1(v584_x_1.clone());
        let v612_x_3 = boxed(2);
        let v613_x_1 = ctor(1, [v612_x_3.clone(), v612_x_2.clone(), v612_x_1.clone()], 0).finish();
        let v613_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_5();
        let v614_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v613_x_2.clone()).push(v613_x_1.clone()));
        let v619_x_1 = s("tacticSeq1Indented");
        let v619_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_2();
        let v619_x_3 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_1();
        let v619_x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        let v614_x_2 = f_l_lean_name_mkstr4(v619_x_4.clone(), v619_x_3.clone(), v619_x_2.clone(), v619_x_1.clone());
        let v614_x_3 = boxed(2);
        let v615_x_1 = ctor(1, [v614_x_3.clone(), v614_x_2.clone(), v614_x_1.clone()], 0).finish();
        let v615_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_5();
        let v616_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v615_x_2.clone()).push(v615_x_1.clone()));
        let v617_x_1 = s("tacticSeq");
        let v617_x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_2();
        let v617_x_3 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_1();
        let v617_x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        let v616_x_2 = f_l_lean_name_mkstr4(v617_x_4.clone(), v617_x_3.clone(), v617_x_2.clone(), v617_x_1.clone());
        let v616_x_3 = boxed(2);
        ctor(1, [v616_x_3.clone(), v616_x_2.clone(), v616_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_1 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_12 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1._closed_12" = { s("Term") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_2 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_25 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1._closed_25" = { s("toString") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_5 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_8 "Lean.Elab.Term.wrapAsyncAsSnapshot._auto_1._closed_8" = { s("exact") } }
    lean_obj::lean_const! {
    /// Node kind for the `Lean.Elab.Term.elabToSyntax` functionality.
    /// It is an implementation detail of `Lean.Elab.Term.elabToSyntax`.
    #[lean_obj::builtin_parser(
        "term",
        decl = "Lean.Parser.Term.elabToSyntax",
        lean_src = "Lean/Elab/Term/TermElabM.lean:846",
        doc
    )]
    #[lean_obj::lean_export("Lean.Parser.Term.elabToSyntax", module = "Lean.Elab.Term.TermElabM")] pub c_l_lean_parser_term_elabtosyntax = {
        let v1485_x_1 = G_L_LEAN_PARSER_NUMLIT.get().clone();
        let v1484_x_1 = s("elabToSyntax% ");
        let v1485_x_2 = f_l_lean_parser_symbol(v1484_x_1.clone());
        let v1486_x_1 = f_l_lean_parser_andthen(v1485_x_2.clone(), v1485_x_1.clone());
        let v1486_x_2 = nat(1024);
        let v1486_x_3 = c_l_lean_parser_term_elabtosyntax_closed_1();
        let v1487_x_1 = f_l_lean_parser_leadingnode(v1486_x_3.clone(), v1486_x_2.clone(), v1486_x_1.clone());
        let v1482_x_1 = 0u8;
        let v1482_x_2 = 1u8;
        let v1482_x_3 = c_l_lean_parser_term_elabtosyntax_closed_1();
        let v1482_x_4 = c_l_lean_parser_term_elabtosyntax_closed_0();
        let v1487_x_2 = f_l_lean_parser_mkantiquot(v1482_x_4.clone(), v1482_x_3.clone(), v1482_x_2, v1482_x_1);
        let v1488_x_1 = f_l_lean_parser_withantiquot(v1487_x_2.clone(), v1487_x_1.clone());
        let v1488_x_2 = c_l_lean_parser_term_elabtosyntax_closed_1();
        f_l_lean_parser_withcache(v1488_x_2.clone(), v1488_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_term_elabtosyntax_closed_0 "Lean.Parser.Term.elabToSyntax._closed_0" = { s("elabToSyntax") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_term_elabtosyntax_closed_1 "Lean.Parser.Term.elabToSyntax._closed_1" = {
        let x_1 = c_l_lean_parser_term_elabtosyntax_closed_0();
        let x_2 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_12();
        let x_3 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_1();
        let x_4 = c_l_lean_elab_term_wrapasyncassnapshot_auto_1_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.FixedTermElabRefPointed", module = "Lean.Elab.Term.TermElabM")] pub c_l_private_lean_elab_term_termelabm_0_lean_elab_term_fixedtermelabrefpointed "_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.FixedTermElabRefPointed" = { boxed(0) } }
}

pub(crate) type DirectTermElab = fn(&mut TermM<'_>, Syntax, LOption<Expr>) -> TermResult<Expr>;

static DIRECT_TERM_ELABS: std::sync::RwLock<rustc_hash::FxHashMap<usize, DirectTermElab>> =
    std::sync::RwLock::new(rustc_hash::FxHashMap::with_hasher(
        rustc_hash::FxBuildHasher,
    ));
static DIRECT_TERM_ELABS_GEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

std::thread_local! {
    static TLS_DIRECT_TERM_ELABS: std::cell::RefCell<(u64, rustc_hash::FxHashMap<usize, DirectTermElab>)> =
        std::cell::RefCell::new((0, rustc_hash::FxHashMap::default()));
}

/// Records the exact `Shared` closure object address of a built-in Rust `TermElab` so
/// `elab_using_elab_fns_aux` can call it directly without packing monad args through `Closure::call`.
pub(crate) fn register_direct_term_elab(closure_addr: usize, f: DirectTermElab) {
    let mut map = DIRECT_TERM_ELABS.write().unwrap_or_else(|e| e.into_inner());
    map.insert(closure_addr, f);
    DIRECT_TERM_ELABS_GEN.fetch_add(1, std::sync::atomic::Ordering::Release);
}

#[inline]
fn lookup_direct_term_elab(closure_addr: usize) -> Option<DirectTermElab> {
    let ver = DIRECT_TERM_ELABS_GEN.load(std::sync::atomic::Ordering::Acquire);
    TLS_DIRECT_TERM_ELABS.with(|cell| {
        let mut guard = cell.borrow_mut();
        if guard.0 != ver {
            let map = DIRECT_TERM_ELABS.read().unwrap_or_else(|e| e.into_inner());
            guard.1 = map.clone();
            guard.0 = ver;
        }
        guard.1.get(&closure_addr).copied()
    })
}
