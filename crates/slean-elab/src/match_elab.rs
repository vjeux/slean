//! Port of Lean v4.36.0's `src/Lean/Elab/Match.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): `match` elaboration helpers on the safe API. The pattern elaboration, dependent
//! elimination and alternative elaboration stay compiled for now.

use crate::options::name_of;
use crate::term::term_elab_m as tem;
use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CoreM, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

static IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static TERM_EXPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicit"]));
static TERM_SYNTHETIC_HOLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "syntheticHole"]));
static H: LeanLazy<Name> = LeanLazy::new(|| name_of(&["h"]));

fn arg(stx: &Syntax, i: u64) -> Syntax {
    lean_calls::init::prelude::get_arg(stx, &Nat::from_u64(i))
}

fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), k)
}

/// `mkUserNameFor e`: a fresh user name for a discriminant, after the variable's own name.
pub fn mk_user_name_for(m: &mut TermM<'_>, e: Expr) -> Result<Name> {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            let n = lean_calls::lean::meta::basic::get_user_name(m.inner_mut(), fvar_id.clone())?;
            lean_calls::lean::core_m::mk_fresh_user_name(m.inner_mut().inner_mut(), n)
        }
        _ => lean_calls::lean::elab::app::mk_fresh_binder_name_at_mk_motive(
            m.inner_mut().inner_mut(),
        ),
    }
}

/// `isAtomicDiscr discr`: an identifier, `@x` or `?x` (aborting on a missing discriminant).
pub fn is_atomic_discr(m: &mut TermM<'_>, discr: Syntax) -> Result<bool> {
    let _ = m;
    if is_of_kind(&discr, IDENT.get()) {
        return Ok(true);
    }
    if (is_of_kind(&discr, TERM_EXPLICIT.get()) || is_of_kind(&discr, TERM_SYNTHETIC_HOLE.get()))
        && is_of_kind(&arg(&discr, 1), IDENT.get())
    {
        return Ok(true);
    }
    if lean_calls::init::prelude::is_missing(&discr) {
        return Err(crate::exception::abort_term_exception());
    }
    Ok(false)
}

/// `elabAtomicDiscr discr`: the term of a discriminant annotation.
pub fn elab_atomic_discr(m: &mut TermM<'_>, discr: &Syntax) -> Result<Expr> {
    tem::elab_term(m, arg(discr, 1), LOption::none(), true, true)
}

/// `mkFreshDiscrIdentFrom stx`: a fresh `h` identifier with `stx`'s source information.
pub fn mk_fresh_discr_ident_from(m: &mut CoreM<'_>, stx: &Syntax) -> Result<Syntax> {
    let n = lean_calls::lean::core_m::mk_fresh_user_name(m, H.get().clone())?;
    Ok(lean_calls::init::meta::defs::mk_ident_from(stx, n, false)
        .raw()
        .clone())
}

/// `elabInaccessible`: `.(e)`.
pub fn elab_inaccessible(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let e = tem::elab_term(m, arg(stx, 1), expected_type_q, true, true)?;
    Ok(lean_calls::lean::expr::mk_inaccessible(e))
}

/// `withPatternElabConfig x`: `x` in pattern mode without error-to-`sorry`.
pub fn with_pattern_elab_config(m: &mut TermM<'_>, x: Obj) -> Result<Obj> {
    let ctx = m
        .ctx()
        .clone()
        .with_err_to_sorry(false)
        .with_in_pattern(true);
    m.with_ctx(&ctx, |m| {
        Closure::cast_ref(&x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

// ---------------------------------------------------------------------------------------------
// The rest of `Lean/Elab/Match.lean` (elab-decl track): discriminants and the match type,
// alternatives, pattern variables, the discriminant refinement, pattern normalization and the
// conversion to dependent-elimination patterns, generalization, and the `match` elaborator.
// Stay compiled: the definitions that build syntax with quotations (`expandSimpleMatch`,
// `checkNumPatterns`, `elabMatchAltViews.loop`, `expandNonAtomicDiscrs?`, `elabNoMatch`,
// `elabNoFun`), `getMatchGeneralizing?`, `precheckMatch`, `mkPatternRefMap` (an `ST` traversal),
// `ToDepElimPattern.main.pack` and `savePatternInfo`, which the ported code calls.

use lean_calls::lean::elab::r#match as compiled;
use lean_obj::{LArray, LString};
use lean_types::lean::elab::r#match::{
    Discr, DiscrApi, ElabMatchTypeAndDiscrsResult, ElabMatchTypeAndDiscrsResultApi,
    GeneralizeResult, GeneralizeResultApi, PatternVarDecl, PatternVarDeclApi,
    ToDepElimPatternState, ToDepElimPatternStateApi,
};
use lean_types::lean::elab::match_alt_view::{MatchAltView, MatchAltViewApi};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::r#match::basic::{AltLHS, AltLHSApi, Pattern, PatternApi};
use lean_types::{List as LList, ListApi, Prod, ProdApi};

static ELAB_MATCH: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "match"]));
static TERM_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static TERM_MATCH: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "match"]));
static TERM_MATCH_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlt"]));
static TERM_MATCH_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));
static NULL_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["null"]));

fn mtext(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

fn mcat(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn is_node_of_null(stx: &Syntax, n: usize) -> bool {
    is_of_kind(stx, NULL_KIND.get()) && num_args(stx) == n
}

fn num_args(stx: &Syntax) -> usize {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { args, .. } => args.len(),
        _ => 0,
    }
}

fn get_args(stx: &Syntax) -> LArray<Syntax> {
    lean_calls::init::prelude::get_args(stx)
}

fn is_none_stx(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => name_beq(kind, NULL_KIND.get()) && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `stx.getSepArgs` / `TSepArray.getElems`: the arguments at even positions.
fn sep_elems(args: &LArray<Syntax>) -> LArray<Syntax> {
    LArray::from_vec(args.iter().step_by(2).cloned().collect())
}

fn trace_match<'a, M: slean_core::rt::trace::TraceM<'a>>(
    m: &mut M,
    msg: impl FnOnce() -> MessageData,
) -> Result<()> {
    slean_core::rt::trace::trace(m, ELAB_MATCH.get(), msg)
}

/// `throwError msg` at a monad at or above `MetaM`.
fn throw_error_m<'a, M: slean_core::rt::trace::TraceM<'a>, T>(
    m: &mut M,
    msg: MessageData,
) -> Result<T> {
    use lean_types::lean::exception::ExceptionApi;
    use slean_core::rt::CoreOps;
    let r = m.trace_core().ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

fn has_loose_bvars(e: &Expr) -> bool {
    use lean_types::expr_data::ExprDataApi;
    e.loose_bvar_range() > 0
}

fn env_of(m: &TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    m.inner().inner().with_state(|s| s.env().clone())
}

fn meta_env(m: &MetaM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    m.inner().with_state(|s| s.env().clone())
}

/// `instantiateMVars e` at `MetaM`.
fn instantiate_mvars_meta(m: &mut MetaM<'_>, e: Expr) -> Expr {
    use lean_types::expr_data::ExprDataApi;
    use lean_types::lean::meta::basic::StateApi;
    if !e.has_expr_mvar() && !e.has_level_mvar() {
        return e;
    }
    let mctx = m.with_state(|s| s.mctx().clone());
    let p = lean_calls::lean::metavar_context::instantiate_m_vars_core(mctx, e);
    let (r, mctx) = (p.fst().clone(), p.snd().clone());
    drop(p);
    m.state().update(|s| s.with_mctx(mctx));
    r
}

/// The Meta context a compiled MetaM combinator (`run`, given its continuation) gives its
/// continuation, for running a `TermElabM` continuation under it (the combinators only change the
/// context, with `withReader`, and do nothing after the continuation).
fn meta_ctx_under(
    m: &mut MetaM<'_>,
    run: impl FnOnce(&mut MetaM<'_>, Obj) -> Result<Obj>,
) -> Result<lean_types::lean::meta::basic::Context> {
    let k = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, |mm, _| {
        Ok(mm.ctx().clone().into_obj())
    });
    let r = run(m, k.into_obj())?;
    Ok(lean_types::lean::meta::basic::Context::from_obj(r))
}

/// `fullApproxDefEq x` in `TermElabM`.
fn full_approx_def_eq_t<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    let ctx = meta_ctx_under(m.inner_mut(), |mm, k| {
        lean_calls::lean::meta::basic::full_approx_def_eq_imp::<Obj>(mm, k)
    })?;
    tem::with_meta_ctx(m, &ctx, x)
}

/// The Meta context, free variables and body a compiled telescope gives its continuation.
fn telescope_ctx(
    m: &mut MetaM<'_>,
    run: impl FnOnce(&mut MetaM<'_>, Obj) -> Result<Obj>,
) -> Result<(lean_types::lean::meta::basic::Context, LArray<Expr>, Expr)> {
    let k = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(2, |mm, args| {
        let mut it = args.into_iter();
        let xs = it.next().expect("a telescope's free variables");
        let body = it.next().expect("a telescope's body");
        let r = Prod::new(
            mm.ctx().clone(),
            Prod::new(LArray::<Expr>::from_obj(xs), Expr::from_obj(body)),
        );
        Ok(r.into_obj())
    });
    let r = run(m, k.into_obj())?;
    let p = Prod::<lean_types::lean::meta::basic::Context, Prod<LArray<Expr>, Expr>>::from_obj(r);
    Ok((
        p.fst().clone(),
        p.snd().fst().clone(),
        p.snd().snd().clone(),
    ))
}

/// `withLocalDecl n bi type k kind` in `TermElabM` (`withLocalDeclImp`, `withNewFVar`).
fn with_local_decl_t<T>(
    m: &mut TermM<'_>,
    n: Name,
    bi: u8,
    ty: Expr,
    kind: u8,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let fvar_id = lean_calls::lean::elab::binders::mk_fresh_fvar_id_at_elab_fun_binder_views(m)?;
    let ctx = m.inner().ctx().clone();
    let lctx = lean_calls::lean::local_context::mk_local_decl(
        ctx.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        bi,
        kind,
    );
    let fvar = lean_calls::lean::expr::mk_f_var(fvar_id);
    let ctx = MetaContextApi::with_lctx(ctx, lctx);
    tem::with_meta_ctx(m, &ctx, |m| with_new_fvar_t(m, fvar, ty, k))
}

/// `withNewFVar fvar fvarType k` in `TermElabM`.
fn with_new_fvar_t<T>(
    m: &mut TermM<'_>,
    fvar: Expr,
    fvar_type: Expr,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
    let c = lean_calls::lean::meta::basic::is_class_q(m.inner_mut(), fvar_type)?;
    let Some(c) = c.get().cloned() else {
        return k(m, fvar);
    };
    let fvar_id = lean_calls::lean::expr::fvar_id_bang(&fvar);
    let decl = lean_calls::lean::meta::basic::f_var_id_get_decl(m.inner_mut(), fvar_id)?;
    if lean_calls::lean::local_context::is_implementation_detail(&decl) {
        return k(m, fvar);
    }
    let ctx = m.inner().ctx().clone();
    let insts = ctx
        .local_instances()
        .clone()
        .push(LocalInstance::mk(c, fvar.clone()));
    let ctx = MetaContextApi::with_local_instances(ctx, insts);
    tem::with_meta_ctx(m, &ctx, |m| k(m, fvar))
}

/// `matchConstInduct e.getAppFn`: the inductive type `e`'s head is, with its levels.
fn match_const_induct(
    env: &lean_types::lean::environment::LeanEnvironment,
    e: &Expr,
) -> Option<lean_types::lean::declaration::InductiveVal> {
    use lean_types::lean::declaration::ConstantInfoView;
    let f = lean_calls::lean::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let info =
        lean_calls::lean::environment::environment_find_q_(env.clone(), decl_name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::InductInfo { val }) => Some(val.clone()),
        _ => None,
    }
}

/// `matchConstCtor e.getAppFn`: the constructor `e`'s head is, with its levels.
fn match_const_ctor(
    env: &lean_types::lean::environment::LeanEnvironment,
    e: &Expr,
) -> Option<(
    lean_types::lean::declaration::ConstructorVal,
    LList<lean_types::lean::level::Level>,
)> {
    use lean_types::lean::declaration::ConstantInfoView;
    let f = lean_calls::lean::expr::get_app_fn(e);
    let ExprView::Const { decl_name, us } = f.view() else {
        return None;
    };
    let info =
        lean_calls::lean::environment::environment_find_q_(env.clone(), decl_name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Some((val.clone(), us.clone())),
        _ => None,
    }
}

fn app_args(e: &Expr) -> Vec<Expr> {
    lean_calls::lean::expr::get_app_args(e.clone())
        .iter()
        .cloned()
        .collect()
}

// ------------------------------------------------------------------- discriminants, match type

/// `elabMatchTypeAndDiscrs discrStxs matchOptMotive matchAltViews expectedType`: the
/// discriminants and the match type (the motive's, when the user gave one, else abstracted from
/// the expected type).
pub fn elab_match_type_and_discrs(
    m: &mut TermM<'_>,
    discr_stxs: &LArray<Syntax>,
    match_opt_motive: &Syntax,
    match_alt_views: LArray<MatchAltView>,
    expected_type: Expr,
) -> Result<ElabMatchTypeAndDiscrsResult> {
    if is_none_stx(match_opt_motive) {
        elab_discrs(
            m,
            discr_stxs,
            match_alt_views,
            expected_type,
            &Nat::from_u64(0),
            LArray::new(),
        )
    } else {
        let match_type_stx = arg(&arg(match_opt_motive, 0), 3);
        let match_type = tem::elab_type(m, match_type_stx)?;
        let p = elab_discrs_with_match_type(m, discr_stxs, match_type.clone())?;
        Ok(ElabMatchTypeAndDiscrsResult::mk(
            p.fst().clone(),
            match_type,
            p.snd().get(),
            match_alt_views,
        ))
    }
}

/// `elabMatchTypeAndDiscrs.elabDiscrsWithMatchType matchType`: the discriminants elaborated
/// against the user's motive.
pub fn elab_discrs_with_match_type(
    m: &mut TermM<'_>,
    discr_stxs: &LArray<Syntax>,
    match_type: Expr,
) -> Result<Prod<LArray<Discr>, lean_types::Boxed<bool>>> {
    use lean_types::BoxedApi;
    let mut discrs: Vec<Discr> = Vec::new();
    let mut i: usize = 0;
    let mut match_type = match_type;
    let mut is_dep = false;
    for discr_stx in discr_stxs.iter() {
        i += 1;
        match_type = lean_calls::lean::meta::basic::whnf(m.inner_mut(), match_type)?;
        match match_type.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let (d, b) = (binder_type.clone(), body.clone());
                let d2 = d.clone();
                let stx = arg(discr_stx, 1);
                let discr = full_approx_def_eq_t(m, |m| {
                    tem::elab_term_ensuring_type(
                        m,
                        stx,
                        LOption::some(d2),
                        true,
                        true,
                        LOption::none(),
                    )
                })?;
                let (discr2, d3) = (discr.clone(), d.clone());
                trace_match(m, move || {
                    slean_core::m!("discr #", i, " ", discr2, " : ", d3)
                })?;
                if has_loose_bvars(&b) {
                    is_dep = true;
                }
                match_type = lean_calls::lean::expr::instantiate1(&b, &discr);
                discrs.push(Discr::mk(discr, LOption::none()));
            }
            _ => {
                let msg = slean_core::m!(
                    "Invalid motive provided to match-expression: Function type with arity ",
                    discr_stxs.len(),
                    " expected"
                );
                return throw_error_m(m, msg);
            }
        }
    }
    Ok(Prod::new(
        LArray::from_vec(discrs),
        lean_types::Boxed::new(is_dep),
    ))
}

/// `elabMatchTypeAndDiscrs.markIsDep r`.
pub fn mark_is_dep(r: ElabMatchTypeAndDiscrsResult) -> ElabMatchTypeAndDiscrsResult {
    r.with_is_dep(true)
}

/// `elabMatchTypeAndDiscrs.expandDiscrIdent stx`: a `_` annotation becomes a fresh `h`.
pub fn expand_discr_ident(m: &mut MetaM<'_>, stx: Syntax) -> Result<Syntax> {
    if is_of_kind(&stx, TERM_HOLE.get()) {
        mk_fresh_discr_ident_from(m.inner_mut(), &stx)
    } else {
        Ok(stx)
    }
}

/// `elabMatchTypeAndDiscrs.elabDiscrs i discrs`: the discriminants from `i` on, the match type
/// abstracted over them from the expected type.
pub fn elab_discrs(
    m: &mut TermM<'_>,
    discr_stxs: &LArray<Syntax>,
    match_alt_views: LArray<MatchAltView>,
    expected_type: Expr,
    i: &Nat,
    discrs: LArray<Discr>,
) -> Result<ElabMatchTypeAndDiscrsResult> {
    let idx = i.to_u64().map(|v| v as usize).unwrap_or(usize::MAX);
    let Some(discr_stx) = discr_stxs.get(idx).cloned() else {
        return Ok(ElabMatchTypeAndDiscrsResult::mk(
            discrs,
            expected_type,
            false,
            match_alt_views,
        ));
    };
    let discr = elab_atomic_discr(m, &discr_stx)?;
    let discr = instantiate_mvars_meta(m.inner_mut(), discr);
    let user_name = mk_user_name_for(m, discr.clone())?;
    let h_q = if is_none_stx(&arg(&discr_stx, 0)) {
        LOption::none()
    } else {
        let h = expand_discr_ident(m.inner_mut(), arg(&arg(&discr_stx, 0), 0))?;
        LOption::some(h)
    };
    let discrs = discrs.push(Discr::mk(discr.clone(), h_q));
    let next = Nat::from_u64(idx as u64 + 1);
    let mut result = elab_discrs(m, discr_stxs, match_alt_views, expected_type, &next, discrs)?;
    let match_type_body = lean_calls::lean::meta::k_abstract::kabstract(
        m.inner_mut(),
        result.match_type().clone(),
        discr.clone(),
        lean_types::init::meta_types::Occurrences::all(),
    )?;
    if has_loose_bvars(&match_type_body) {
        result = mark_is_dep(result);
    }
    let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), discr)?;
    let ty = instantiate_mvars_meta(m.inner_mut(), ty);
    let discr_type = transform_used_let_only(m, ty)?;
    let match_type = lean_calls::lean::expr::mk_forall(
        user_name,
        lean_types::lean::expr::BinderInfo::Default as u8,
        discr_type,
        match_type_body,
    );
    Ok(result.with_match_type(match_type))
}

/// `transform (usedLetOnly := true) e` in `TermElabM` (default `pre` and `post`).
fn transform_used_let_only(m: &mut TermM<'_>, e: Expr) -> Result<Expr> {
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    let pre = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |_, _| {
        Ok(TransformStep::r#continue(LOption::none()).into_obj())
    });
    let post = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |_, args| {
        let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
        Ok(TransformStep::done(e).into_obj())
    });
    compiled::transform_at_elab_discrs(m, e, pre.into_obj(), post.into_obj(), true, false)
}

// --------------------------------------------------------------------------------- alternatives

/// `getMatchAlt k alt`: the view of a `| ps,* => rhs` alternative (one pattern group).
pub fn get_match_alt(k: &LList<Name>, alt: Syntax) -> LOption<MatchAltView> {
    let _ = k;
    if !is_of_kind(&alt, TERM_MATCH_ALT.get()) {
        return LOption::none();
    }
    let lhs = arg(&alt, 1);
    if !is_node_of_null(&lhs, 1) {
        return LOption::none();
    }
    let patterns = sep_elems(&get_args(&arg(&lhs, 0)));
    let rhs = arg(&alt, 3);
    LOption::some(MatchAltView::mk(
        alt,
        patterns,
        lhs,
        lean_types::init::prelude::TSyntax::mk(rhs),
    ))
}

/// `getMatchAlts k stx`: the alternatives of a `match` expression.
pub fn get_match_alts(k: &LList<Name>, stx: Syntax) -> LArray<MatchAltView> {
    if !is_of_kind(&stx, TERM_MATCH.get()) {
        return LArray::new();
    }
    let gen_ = arg(&stx, 1);
    if !is_none_stx(&gen_) && !is_node_of_null(&gen_, 1) {
        return LArray::new();
    }
    let motive = arg(&stx, 2);
    if !is_none_stx(&motive) && !is_node_of_null(&motive, 1) {
        return LArray::new();
    }
    let alts = arg(&stx, 5);
    if !is_of_kind(&alts, TERM_MATCH_ALTS.get()) {
        return LArray::new();
    }
    let alts = get_args(&arg(&alts, 0));
    let v: Vec<MatchAltView> = alts
        .iter()
        .filter_map(|a| get_match_alt(k, a.clone()).get().cloned())
        .collect();
    LArray::from_vec(v)
}

// ---------------------------------------------------------------------------- pattern variables

/// `withPatternVars pVars k`: `k` with a local declaration of a fresh type per pattern variable.
pub fn with_pattern_vars(m: &mut TermM<'_>, p_vars: LArray<Syntax>, k: Obj) -> Result<Obj> {
    with_pattern_vars_loop(m, p_vars, k, Nat::from_u64(0), LArray::new(), LArray::new())
}

/// `withPatternVars.loop i decls userNames`.
pub fn with_pattern_vars_loop(
    m: &mut TermM<'_>,
    p_vars: LArray<Syntax>,
    k: Obj,
    i: Nat,
    decls: LArray<PatternVarDecl>,
    user_names: LArray<Name>,
) -> Result<Obj> {
    let idx = i.to_u64().map(|v| v as usize).unwrap_or(usize::MAX);
    let Some(p) = p_vars.get(idx).cloned() else {
        return Closure::from_obj(k)
            .call(m, vec![decls.into_obj()])
            .map_err(Exception::from_obj);
    };
    let ty = lean_calls::lean::meta::basic::mk_fresh_type_m_var(
        m.inner_mut(),
        lean_types::lean::metavar_context::MetavarKind::Natural as u8,
        Name::anonymous(),
    )?;
    let n = lean_calls::init::prelude::get_id(&p);
    let kind = lean_calls::lean::local_context::of_binder_name(&n);
    with_local_decl_t(
        m,
        n,
        lean_types::lean::expr::BinderInfo::Default as u8,
        ty,
        kind,
        move |m, x| {
            let decls = decls.push(PatternVarDecl::mk(lean_calls::lean::expr::fvar_id_bang(&x)));
            let user_names = user_names.push(Name::anonymous());
            with_pattern_vars_loop(
                m,
                p_vars,
                k,
                Nat::from_u64(idx as u64 + 1),
                decls,
                user_names,
            )
        },
    )
}

// ------------------------------------------------------------------ discriminant refinement

/// `findDiscrRefinementPath pattern expected`: the path to the index of the discriminant's type
/// that the pattern's type disagrees on, if the disagreement can be refined.
pub fn find_discr_refinement_path(
    m: &mut MetaM<'_>,
    pattern: Expr,
    expected: Expr,
) -> Result<LOption<LList<Nat>>> {
    let t = lean_calls::lean::meta::basic::infer_type(m, pattern)?;
    let t = instantiate_mvars_meta(m, t);
    go_type(m, t, expected)
}

/// `findDiscrRefinementPath.checkCompatibleApps t d`: both are applications of constants, with
/// as many arguments, whose heads are definitionally equal.
pub fn check_compatible_apps(m: &mut MetaM<'_>, t: &Expr, d: &Expr) -> Result<LOption<Obj>> {
    if !matches!(d.view(), ExprView::App { .. }) {
        return Ok(LOption::none());
    }
    if lean_calls::lean::expr::get_app_num_args(t) != lean_calls::lean::expr::get_app_num_args(d) {
        return Ok(LOption::none());
    }
    let t_fn = lean_calls::lean::expr::get_app_fn(t);
    let d_fn = lean_calls::lean::expr::get_app_fn(d);
    if !(matches!(t_fn.view(), ExprView::Const { .. })
        && matches!(d_fn.view(), ExprView::Const { .. }))
    {
        return Ok(LOption::none());
    }
    if !lean_calls::lean::meta::basic::is_expr_def_eq(m, t_fn, d_fn)? {
        return Ok(LOption::none());
    }
    Ok(LOption::some(Obj::boxed(0)))
}

fn nat_list_cons(i: usize, rest: LList<Nat>) -> LList<Nat> {
    LList::cons(Nat::from_u64(i as u64), rest)
}

/// `findDiscrRefinementPath.goType t d`: the visitor for inductive types.
pub fn go_type(m: &mut MetaM<'_>, t: Expr, d: Expr) -> Result<LOption<LList<Nat>>> {
    let t = lean_calls::lean::meta::basic::whnf(m, t)?;
    let d = lean_calls::lean::meta::basic::whnf(m, d)?;
    if check_compatible_apps(m, &t, &d)?.get().is_none() {
        return Ok(LOption::none());
    }
    let env = meta_env(m);
    let Some(info) = match_const_induct(&env, &t) else {
        return Ok(LOption::none());
    };
    use lean_types::lean::declaration::InductiveValApi;
    let num_params = info.num_params().to_u64().unwrap_or(u64::MAX) as usize;
    let (t_args, d_args) = (app_args(&t), app_args(&d));
    let default = || lean_calls::lean::expr::mk_sort(lean_types::lean::level::Level::zero());
    for i in 0..num_params {
        let t_arg = t_args.get(i).cloned().unwrap_or_else(default);
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !lean_calls::lean::meta::basic::is_expr_def_eq(m, t_arg.clone(), d_arg.clone())? {
            return Ok(match go_type(m, t_arg, d_arg)?.get() {
                Some(p) => LOption::some(nat_list_cons(i, p.clone())),
                None => LOption::none(),
            });
        }
    }
    for i in num_params..t_args.len() {
        let t_arg = t_args[i].clone();
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !lean_calls::lean::meta::basic::is_expr_def_eq(m, t_arg.clone(), d_arg.clone())? {
            return Ok(match go_index(m, t_arg, d_arg)?.get() {
                Some(p) => LOption::some(nat_list_cons(i, p.clone())),
                None => LOption::none(),
            });
        }
    }
    Ok(LOption::none())
}

/// `findDiscrRefinementPath.goIndex t d`: the visitor for indexed families.
pub fn go_index(m: &mut MetaM<'_>, t: Expr, d: Expr) -> Result<LOption<LList<Nat>>> {
    let t = lean_calls::lean::meta::basic::whnf_d(m, t)?;
    let d = lean_calls::lean::meta::basic::whnf_d(m, d)?;
    if matches!(t.view(), ExprView::Fvar { .. }) || matches!(d.view(), ExprView::Fvar { .. }) {
        return Ok(LOption::some(LList::nil()));
    }
    if check_compatible_apps(m, &t, &d)?.get().is_none() {
        return Ok(LOption::none());
    }
    let env = meta_env(m);
    let Some((info, _)) = match_const_ctor(&env, &t) else {
        return Ok(LOption::none());
    };
    use lean_types::lean::declaration::ConstructorValApi;
    let num_params = info.num_params().to_u64().unwrap_or(u64::MAX) as usize;
    let (t_args, d_args) = (app_args(&t), app_args(&d));
    let default = || lean_calls::lean::expr::mk_sort(lean_types::lean::level::Level::zero());
    for i in 0..num_params {
        let t_arg = t_args.get(i).cloned().unwrap_or_else(default);
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !lean_calls::lean::meta::basic::is_expr_def_eq(m, t_arg, d_arg)? {
            return Ok(LOption::none());
        }
    }
    for i in num_params..t_args.len() {
        let t_arg = t_args.get(i).cloned().unwrap_or_else(default);
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !lean_calls::lean::meta::basic::is_expr_def_eq(m, t_arg.clone(), d_arg.clone())? {
            return Ok(match go_index(m, t_arg, d_arg)?.get() {
                Some(p) => LOption::some(nat_list_cons(i, p.clone())),
                None => LOption::none(),
            });
        }
    }
    Ok(LOption::none())
}

/// `eraseIndices type`: the type with its (nested) indices replaced by fresh metavariables.
pub fn erase_indices(m: &mut MetaM<'_>, ty: Expr) -> Result<Expr> {
    let ty2 = lean_calls::lean::meta::basic::whnf_d(m, ty.clone())?;
    let env = meta_env(m);
    let Some(info) = match_const_induct(&env, &ty2) else {
        return Ok(ty);
    };
    use lean_types::lean::declaration::InductiveValApi;
    let num_params = info.num_params().to_u64().unwrap_or(u64::MAX) as usize;
    let args = app_args(&ty2);
    let mut params = Vec::new();
    for a in args.iter().take(num_params) {
        params.push(erase_indices(m, a.clone())?);
    }
    let f = lean_calls::lean::expr::get_app_fn(&ty2);
    let result = lean_calls::lean::expr::mk_app_n(f, &LArray::from_vec(params));
    let result_type = lean_calls::lean::meta::basic::infer_type(m, result.clone())?;
    let n_indices = args.len().saturating_sub(num_params);
    let r = lean_calls::lean::meta::basic::forall_meta_telescope_reducing(
        m,
        result_type,
        LOption::some(Nat::from_u64(n_indices as u64)),
        lean_types::lean::metavar_context::MetavarKind::Natural as u8,
    )?;
    let new_indices = r.fst().clone();
    Ok(lean_calls::lean::expr::mk_app_n(result, &new_indices))
}

// ------------------------------------------------------------------------- ToDepElimPattern

use lean_types::lean::elab::r#match::{
    Context as DepElimContext, ContextApi as DepElimContextApi, TopSortState, TopSortStateApi,
};
use lean_types::monad::{ToDepElimPatternM, TopSortM};

static PPROD_MK: LeanLazy<Name> = LeanLazy::new(|| name_of(&["PProd", "mk"]));
static MATCH_NAME: LeanLazy<Name> = LeanLazy::new(|| name_of(&["match"]));

fn is_anon(n: &Name) -> bool {
    matches!(n.view(), lean_types::init::prelude::NameView::Anonymous)
}

/// `toMessageData xs` for an array of expressions (`MessageData.ofList` of `ofExpr`s).
fn msg_of_exprs(xs: &LArray<Expr>) -> MessageData {
    let ms: Vec<MessageData> = xs
        .iter()
        .map(|x| lean_calls::lean::message::of_expr(x.clone()))
        .collect();
    lean_calls::lean::message::of_list(LList::from_vec(ms))
}

fn expr_eqv(a: &Expr, b: &Expr) -> bool {
    lean_calls::lean::expr::eqv(a, b)
}

fn is_fvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Fvar { .. })
}

fn is_mvar(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Mvar { .. })
}

fn fvar_id_cmp(
    a: &lean_types::lean::expr::FVarId,
    b: &lean_types::lean::expr::FVarId,
) -> core::cmp::Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

fn mvar_id_cmp(
    a: &lean_types::lean::expr::MVarId,
    b: &lean_types::lean::expr::MVarId,
) -> core::cmp::Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

fn fvar_id_eq(a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId) -> bool {
    name_beq(a.name(), b.name())
}

/// `ToDepElimPattern.throwInvalidPattern e`.
pub fn throw_invalid_pattern(m: &mut MetaM<'_>, e: Expr) -> Result<Obj> {
    let msg = mcat(
        mtext("Invalid pattern"),
        lean_calls::lean::message::indent_expr(e),
    );
    throw_error_m(m, msg)
}

/// `ToDepElimPattern.isExplicitPatternVar e`: `e` is a pattern variable the user wrote.
pub fn is_explicit_pattern_var(m: &mut ToDepElimPatternM<'_>, e: &Expr) -> Result<bool> {
    if let ExprView::Fvar { fvar_id } = e.view() {
        Ok(m.ctx()
            .explicit_pattern_vars()
            .iter()
            .any(|x| fvar_id_eq(x, fvar_id)))
    } else {
        Ok(false)
    }
}

/// `ToDepElimPattern.withMVar mvarId x`: `x` remembering the metavariable's user name, when the
/// context has none yet.
pub fn with_mvar(
    m: &mut ToDepElimPatternM<'_>,
    mvar_id: lean_types::lean::expr::MVarId,
    x: Obj,
) -> Result<Obj> {
    with_mvar_core(m, mvar_id, |m| {
        Closure::from_obj(x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

fn with_mvar_core<T>(
    m: &mut ToDepElimPatternM<'_>,
    mvar_id: lean_types::lean::expr::MVarId,
    x: impl FnOnce(&mut ToDepElimPatternM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl =
        lean_calls::lean::meta::basic::m_var_id_get_decl(m.inner_mut().inner_mut(), mvar_id)?;
    let user_name = decl.user_name().clone();
    if !is_anon(&user_name) && is_anon(m.ctx().user_name()) {
        let ctx = m.ctx().clone().with_user_name(user_name);
        m.with_ctx(&ctx, |m| x(m))
    } else {
        x(m)
    }
}

/// `ToDepElimPattern.applyRefMap e map`: restores the `patternWithRef` annotations of
/// `mkPatternRefMap` on the subterms that lost them.
pub fn apply_ref_map(e: &Expr, map: Obj) -> Expr {
    use lean_containers::hash_map::HashMapExt;
    let map = lean_types::lean_std::data::hash_map::basic::HashMap::<Expr, Expr>::from_obj(map);
    let f = Closure::from_fn(1, move |args| {
        let e = Expr::from_obj(args.into_iter().next().expect("a subterm"));
        if lean_calls::lean::expr::pattern_with_ref_q(&e)
            .get()
            .is_some()
        {
            return LOption::some(e).into_obj();
        }
        match map.get(&e) {
            Some(e_with_ref) => LOption::some(e_with_ref.clone()).into_obj(),
            None => LOption::<Expr>::none().into_obj(),
        }
    });
    lean_calls::lean::util::replace_expr::replace(&f.into_obj(), e)
}

/// `ToDepElimPattern.whnfPreservingPatternRef e`: `whnf`, keeping the `patternWithRef`
/// annotations unless the result is a constructor application.
pub fn whnf_preserving_pattern_ref(m: &mut MetaM<'_>, e: Expr) -> Result<Expr> {
    let e_new = lean_calls::lean::meta::basic::whnf(m, e.clone())?;
    if lean_calls::lean::meta::ctor_recognizer::is_constructor_app(m, e_new.clone())? {
        Ok(e_new)
    } else {
        let map = compiled::mk_pattern_ref_map(e);
        Ok(apply_ref_map(&e_new, map))
    }
}

/// `ToDepElimPattern.normalize e`: the pattern normalized (inaccessible annotations where the
/// pattern cannot be matched on), its pattern variables collected.
pub fn normalize(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<Expr> {
    if let Some(e) = lean_calls::lean::expr::inaccessible_q(&e).get().cloned() {
        return process_inaccessible(m, e);
    }
    if let Some(p) = lean_calls::lean::expr::pattern_with_ref_q(&e)
        .get()
        .cloned()
    {
        let (r, e) = (p.fst().clone(), p.snd().clone());
        let e = normalize(m, e)?;
        return Ok(lean_calls::lean::expr::mk_pattern_with_ref(e, r));
    }
    if let Some(p) = lean_calls::lean::util::recognizers::array_lit_q(&e)
        .get()
        .cloned()
    {
        let (alpha, lits) = (p.fst().clone(), p.snd().clone());
        let mut new_lits = Vec::new();
        for l in lits.iter() {
            new_lits.push(normalize(m, l.clone())?);
        }
        return lean_calls::lean::meta::app_builder::mk_array_lit(
            m.inner_mut().inner_mut(),
            alpha,
            LList::from_vec(new_lits),
        );
    }
    if let Some(e) = lean_calls::lean::meta::r#match::named_patterns::is_named_pattern_q(&e)
        .get()
        .cloned()
    {
        let args = app_args(&e);
        let x = args[1].clone();
        let p = args[2].clone();
        let h = args[3].clone();
        if !(is_fvar(&lean_calls::lean::expr::consume_m_data(&x))
            && is_fvar(&lean_calls::lean::expr::consume_m_data(&h)))
        {
            return throw_error_m(
                m,
                mtext("Unexpected occurrence of auxiliary declaration 'namedPattern'"),
            );
        }
        add_var(m, x.clone())?;
        let p = normalize(m, p)?;
        add_var(m, h.clone())?;
        let f = lean_calls::lean::expr::get_app_fn(&e);
        let r = lean_calls::lean::expr::mk_app(
            lean_calls::lean::expr::mk_app(
                lean_calls::lean::expr::mk_app(
                    lean_calls::lean::expr::mk_app(f, args[0].clone()),
                    x,
                ),
                p,
            ),
            h,
        );
        return Ok(r);
    }
    if lean_calls::lean::meta::r#match::value::is_match_value(m.inner_mut().inner_mut(), e.clone())?
    {
        return Ok(e);
    }
    if is_fvar(&e) {
        if is_explicit_pattern_var(m, &e)? {
            return process_var(m, e);
        }
        return Ok(lean_calls::lean::expr::mk_inaccessible(e));
    }
    let f = lean_calls::lean::expr::get_app_fn(&e);
    if is_mvar(&f) {
        let e_new = instantiate_mvars_meta(m.inner_mut().inner_mut(), e.clone());
        if !expr_eqv(&e_new, &e) {
            let mvar_id = lean_calls::lean::expr::mvar_id_bang(&f);
            return with_mvar_core(m, mvar_id, |m| normalize(m, e_new));
        } else if is_mvar(&e) {
            let mvar_id = lean_calls::lean::expr::mvar_id_bang(&e);
            return with_mvar_core(m, mvar_id, |m| process_var(m, e));
        } else {
            let r = throw_invalid_pattern(m.inner_mut().inner_mut(), e)?;
            return Ok(Expr::from_obj(r));
        }
    }
    let e_new = whnf_preserving_pattern_ref(m.inner_mut().inner_mut(), e.clone())?;
    if !expr_eqv(&e_new, &e) {
        return normalize(m, e_new);
    }
    let env = env_of(m.inner());
    match match_const_ctor(&env, &e) {
        None => {
            let e = instantiate_mvars_meta(m.inner_mut().inner_mut(), e);
            let e = lean_calls::lean::meta::transform::erase_inaccessible_annotations(
                m.inner_mut().inner_mut().inner_mut(),
                e,
            )?;
            Ok(lean_calls::lean::expr::mk_inaccessible(e))
        }
        Some((v, _)) => {
            use lean_types::lean::declaration::ConstructorValApi;
            let args = app_args(&e);
            let num_params = nat_usize_m(v.num_params());
            let num_fields = nat_usize_m(v.num_fields());
            if args.len() != num_params.saturating_add(num_fields) {
                let r = throw_invalid_pattern(m.inner_mut().inner_mut(), e)?;
                return Ok(Expr::from_obj(r));
            }
            let mut new_args = Vec::with_capacity(args.len());
            for p in args.iter().take(num_params) {
                new_args.push(instantiate_mvars_meta(m.inner_mut().inner_mut(), p.clone()));
            }
            for p in args.iter().skip(num_params) {
                new_args.push(normalize(m, p.clone())?);
            }
            Ok(lean_calls::lean::expr::mk_app_n(
                f,
                &LArray::from_vec(new_args),
            ))
        }
    }
}

fn nat_usize_m(n: &Nat) -> usize {
    n.to_u64().map(|v| v as usize).unwrap_or(usize::MAX)
}

/// `normalize.addVar e`: records a pattern variable, once.
pub fn add_var(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<()> {
    let e = lean_calls::lean::meta::transform::erase_pattern_ref_annotations(
        m.inner_mut().inner_mut().inner_mut(),
        e,
    )?;
    let seen = m.with_state(|s| s.pattern_vars().iter().any(|x| expr_eqv(x, &e)));
    if !seen {
        m.state().update(|s| {
            let vars = s.pattern_vars().clone().push(e);
            ToDepElimPatternState::mk(vars)
        });
    }
    Ok(())
}

/// `normalize.processVar e`: a pattern variable (inaccessible when it occurred before).
pub fn process_var(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<Expr> {
    let e2 = lean_calls::lean::meta::transform::erase_pattern_ref_annotations(
        m.inner_mut().inner_mut().inner_mut(),
        e.clone(),
    )?;
    let seen = m.with_state(|s| s.pattern_vars().iter().any(|x| expr_eqv(x, &e2)));
    if seen {
        let e = lean_calls::lean::meta::transform::erase_inaccessible_annotations(
            m.inner_mut().inner_mut().inner_mut(),
            e,
        )?;
        return Ok(lean_calls::lean::expr::mk_inaccessible(e));
    }
    if is_mvar(&e2) {
        let user_name = m.ctx().user_name().clone();
        lean_calls::lean::meta::tactic::util::set_tag(
            m.inner_mut().inner_mut(),
            lean_calls::lean::expr::mvar_id_bang(&e2),
            user_name,
        )?;
    }
    m.state().update(|s| {
        let vars = s.pattern_vars().clone().push(e2);
        ToDepElimPatternState::mk(vars)
    });
    Ok(e)
}

/// `normalize.processInaccessible e`: the body of an inaccessible pattern `.(e)`.
pub fn process_inaccessible(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<Expr> {
    let e2 = lean_calls::lean::meta::transform::erase_pattern_ref_annotations(
        m.inner_mut().inner_mut().inner_mut(),
        e.clone(),
    )?;
    if is_fvar(&e2) {
        if is_explicit_pattern_var(m, &e2)? {
            return process_var(m, e);
        }
        return Ok(lean_calls::lean::expr::mk_inaccessible(e));
    }
    let f = lean_calls::lean::expr::get_app_fn(&e2);
    if is_mvar(&f) {
        let e_new = instantiate_mvars_meta(m.inner_mut().inner_mut(), e2.clone());
        if !expr_eqv(&e_new, &e2) {
            let mvar_id = lean_calls::lean::expr::mvar_id_bang(&f);
            with_mvar_core(m, mvar_id, |m| process_inaccessible(m, e_new))
        } else if is_mvar(&e2) {
            let mvar_id = lean_calls::lean::expr::mvar_id_bang(&e2);
            with_mvar_core(m, mvar_id, |m| process_var(m, e2))
        } else {
            let r = throw_invalid_pattern(m.inner_mut().inner_mut(), e)?;
            Ok(Expr::from_obj(r))
        }
    } else {
        let e = instantiate_mvars_meta(m.inner_mut().inner_mut(), e);
        let e = lean_calls::lean::meta::transform::erase_inaccessible_annotations(
            m.inner_mut().inner_mut().inner_mut(),
            e,
        )?;
        Ok(lean_calls::lean::expr::mk_inaccessible(e))
    }
}

/// `ToDepElimPattern.packMatchTypePatterns matchType ps`: `PProd.mk` nests of the match type
/// and the patterns.
pub fn pack_match_type_patterns(
    m: &mut MetaM<'_>,
    match_type: Expr,
    ps: &LArray<Expr>,
) -> Result<Expr> {
    let mut result = match_type;
    for p in ps.iter() {
        result = lean_calls::lean::meta::app_builder::mk_app_m(
            m,
            PPROD_MK.get().clone(),
            LArray::from_vec(vec![result, p.clone()]),
        )?;
    }
    Ok(result)
}

/// `ToDepElimPattern.unpackMatchTypePatterns p`: the inverse of `packMatchTypePatterns`.
pub fn unpack_match_type_patterns(p: Expr) -> Prod<Expr, LArray<Expr>> {
    if lean_calls::lean::expr::is_app_of(&p, PPROD_MK.get()) {
        let args = app_args(&p);
        let r = unpack_match_type_patterns(args[2].clone());
        let (match_type, ps) = (r.fst().clone(), r.snd().clone());
        Prod::new(match_type, ps.push(args[3].clone()))
    } else {
        Prod::new(p, LArray::new())
    }
}

/// `ToDepElimPattern.toPattern e`: the `Pattern` a normalized pattern encodes.
pub fn to_pattern(m: &mut MetaM<'_>, e: Expr) -> Result<Pattern> {
    if let Some(e) = lean_calls::lean::expr::inaccessible_q(&e).get().cloned() {
        return Ok(Pattern::inaccessible(e));
    }
    if let Some(p) = lean_calls::lean::util::recognizers::array_lit_q(&e)
        .get()
        .cloned()
    {
        let (alpha, lits) = (p.fst().clone(), p.snd().clone());
        let mut ps = Vec::new();
        for l in lits.iter() {
            ps.push(to_pattern(m, l.clone())?);
        }
        return Ok(Pattern::array_lit(alpha, LList::from_vec(ps)));
    }
    if let Some(e) = lean_calls::lean::meta::r#match::named_patterns::is_named_pattern_q(&e)
        .get()
        .cloned()
    {
        let args = app_args(&e);
        let p = to_pattern(m, args[2].clone())?;
        return match (args[1].view(), args[3].view()) {
            (ExprView::Fvar { fvar_id: x }, ExprView::Fvar { fvar_id: h }) => {
                Ok(Pattern::r#as(x.clone(), p, h.clone()))
            }
            _ => throw_error_m(
                m,
                mtext("Unexpected occurrence of auxiliary declaration 'namedPattern'"),
            ),
        };
    }
    if lean_calls::lean::meta::r#match::value::is_match_value(m, e.clone())? {
        let v = lean_calls::lean::meta::lit_values::norm_lit_value(m, e)?;
        return Ok(Pattern::val(v));
    }
    if let ExprView::Fvar { fvar_id } = e.view() {
        return Ok(Pattern::var(fvar_id.clone()));
    }
    let env = meta_env(m);
    match match_const_ctor(&env, &e) {
        None => {
            // `unreachable!` in `MetaM`: Lean's panic, whose result is `MetaM`'s default action.
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Elab.Match"),
                &LString::new(
                    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.toPattern",
                ),
                Nat::from_u64(622),
                Nat::from_u64(44),
                &LString::new("unreachable code has been reached"),
            );
            compiled::panic_at_to_pattern(m, msg)
        }
        Some((v, us)) => {
            use lean_types::lean::declaration::ConstructorValApi;
            let args = app_args(&e);
            let num_params = nat_usize_m(v.num_params());
            let mut params = Vec::new();
            for p in args.iter().take(num_params) {
                params.push(instantiate_mvars_meta(m, p.clone()));
            }
            let mut fields = Vec::new();
            for p in args.iter().skip(num_params) {
                fields.push(to_pattern(m, p.clone())?);
            }
            use lean_types::lean::declaration::ConstantValApi;
            Ok(Pattern::ctor(
                v.to_constant_val().name().clone(),
                us,
                LList::from_vec(params),
                LList::from_vec(fields),
            ))
        }
    }
}

/// `ToDepElimPattern.topSort patternVars`: the pattern variables ordered so that each comes after
/// the variables its type depends on.
pub fn top_sort(m: &mut TermM<'_>, pattern_vars: &LArray<Expr>) -> Result<LArray<Expr>> {
    use lean_containers::TreeSetExt;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    let init = TopSortState::mk(TreeSet::empty(), TreeSet::empty(), LArray::new());
    let (r, s) = lean_obj::monad::StateLayer::run(init, m.reborrow(), |sm| {
        let sm = &mut sm.reborrow();
        for e in pattern_vars.iter() {
            visit(sm, pattern_vars, e.clone())?;
        }
        Ok(())
    });
    r?;
    Ok(s.result().clone())
}

/// `topSort.visit e`.
pub fn visit(m: &mut TopSortM<'_>, pattern_vars: &LArray<Expr>, e: Expr) -> Result<()> {
    use lean_containers::TreeSetExt;
    match e.view() {
        ExprView::Proj { r#struct, .. } => visit(m, pattern_vars, r#struct.clone()),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            let (d, b) = (binder_type.clone(), body.clone());
            visit(m, pattern_vars, d)?;
            visit(m, pattern_vars, b)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
            visit(m, pattern_vars, t)?;
            visit(m, pattern_vars, v)?;
            visit(m, pattern_vars, b)
        }
        ExprView::App { r#fn, arg } => {
            let (f, a) = (r#fn.clone(), arg.clone());
            visit(m, pattern_vars, f)?;
            visit(m, pattern_vars, a)
        }
        ExprView::Mdata { expr, .. } => visit(m, pattern_vars, expr.clone()),
        ExprView::Mvar { mvar_id } => {
            let mvar_id = mvar_id.clone();
            let v = instantiate_mvars_meta(m.inner_mut().inner_mut(), e.clone());
            if !is_mvar(&v) {
                visit(m, pattern_vars, v)
            } else if pattern_vars.iter().any(|x| expr_eqv(x, &e)) {
                if !m.with_state(|s| s.visited_m_vars().contains(mvar_id_cmp, &mvar_id)) {
                    m.state().update(|s| {
                        let vs = s
                            .visited_m_vars()
                            .clone()
                            .insert(mvar_id_cmp, mvar_id.clone());
                        s.with_visited_m_vars(vs)
                    });
                    use lean_types::lean::metavar_context::MetavarDeclApi;
                    let decl = lean_calls::lean::meta::basic::m_var_id_get_decl(
                        m.inner_mut().inner_mut(),
                        mvar_id,
                    )?;
                    visit(m, pattern_vars, decl.r#type().clone())?;
                    m.state().update(|s| {
                        let r = s.result().clone().push(e);
                        s.with_result(r)
                    });
                }
                Ok(())
            } else {
                Ok(())
            }
        }
        ExprView::Fvar { fvar_id } => {
            let fvar_id = fvar_id.clone();
            if pattern_vars.iter().any(|x| expr_eqv(x, &e)) {
                if !m.with_state(|s| s.visited_f_vars().contains(fvar_id_cmp, &fvar_id)) {
                    m.state().update(|s| {
                        let vs = s
                            .visited_f_vars()
                            .clone()
                            .insert(fvar_id_cmp, fvar_id.clone());
                        s.with_visited_f_vars(vs)
                    });
                    let ty = lean_calls::lean::meta::basic::get_type(
                        m.inner_mut().inner_mut(),
                        fvar_id,
                    )?;
                    visit(m, pattern_vars, ty)?;
                    m.state().update(|s| {
                        let r = s.result().clone().push(e);
                        s.with_result(r)
                    });
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `ToDepElimPattern.main patternVarDecls ps matchType k`: the patterns normalized, their
/// pattern variables (explicit and implicit) abstracted and redeclared, then `k` with their
/// local declarations, the patterns and the match type.
pub fn main(
    m: &mut TermM<'_>,
    pattern_var_decls: LArray<PatternVarDecl>,
    ps: LArray<Expr>,
    match_type: Expr,
    k: Obj,
) -> Result<Obj> {
    use lean_types::lean::elab::r#match::{ToDepElimPatternState, ToDepElimPatternStateApi};
    let explicit_pattern_vars: LArray<lean_types::lean::expr::FVarId> = LArray::from_vec(
        pattern_var_decls
            .iter()
            .map(|d| d.fvar_id().clone())
            .collect(),
    );
    let ctx = DepElimContext::mk(Name::anonymous(), explicit_pattern_vars.clone());
    let (r, s) = lean_obj::monad::Layer::run(
        &ctx,
        ToDepElimPatternState::mk(LArray::new()),
        m.reborrow(),
        |lm| {
            let lm = &mut lm.reborrow();
            let mut out = Vec::with_capacity(ps.len());
            for p in ps.iter() {
                out.push(normalize(lm, p.clone())?);
            }
            Ok::<_, Exception>(LArray::from_vec(out))
        },
    );
    let ps = r?;
    let pattern_vars = top_sort(m, s.pattern_vars())?;
    let pv2 = pattern_vars.clone();
    trace_match(m, move || {
        mcat(mtext("patternVars after topSort: "), msg_of_exprs(&pv2))
    })?;
    for explicit in explicit_pattern_vars.iter() {
        let x = lean_calls::lean::expr::mk_f_var(explicit.clone());
        if !pattern_vars.iter().any(|p| expr_eqv(p, &x)) {
            let pats: Vec<MessageData> = ps
                .iter()
                .map(|p| lean_calls::lean::message::of_expr(p.clone()))
                .collect();
            let joined = lean_calls::lean::message::join_sep(
                LList::from_vec(pats),
                lean_calls::lean::message::string_to_message_data(LString::new("\n\n")),
            );
            let msg = mcat(
                slean_core::m!(
                    "Invalid pattern(s): `",
                    x,
                    "` is an explicit pattern variable, but it only occurs in positions that are inaccessible to pattern matching:"
                ),
                lean_calls::lean::message::indent_d(joined),
            );
            return with_in_pattern(m, |m| throw_error_m(m, msg));
        }
    }
    let packed = compiled::pack(m.inner_mut(), pattern_vars, ps, match_type)?;
    let packed2 = packed.clone();
    trace_match(m, move || slean_core::m!("packed: ", packed2))?;
    with_erased_fvars(m, explicit_pattern_vars, |m| {
        lean_calls::lean::meta::check::meta_check(
            m.inner_mut(),
            packed.clone(),
            lean_types::init::meta_types::TransparencyMode::All as u8,
        )?;
        unpack_core(
            m,
            packed,
            LArray::new(),
            &mut |m, pattern_vars, patterns, match_type| {
                let mut local_decls = Vec::with_capacity(pattern_vars.len());
                for x in pattern_vars.iter() {
                    local_decls.push(lean_calls::lean::meta::basic::f_var_id_get_decl(
                        m.inner_mut(),
                        lean_calls::lean::expr::fvar_id_bang(x),
                    )?);
                }
                let (pv2, mt2) = (pattern_vars.clone(), match_type.clone());
                trace_match(m, move || {
                    mcat(
                        mcat(mtext("patternVars: "), msg_of_exprs(&pv2)),
                        slean_core::m!(", matchType: ", mt2),
                    )
                })?;
                let mut pats = Vec::with_capacity(patterns.len());
                for p in patterns.iter() {
                    pats.push(to_pattern(m.inner_mut(), p.clone())?);
                }
                Closure::from_obj(k.clone())
                    .call(
                        m,
                        vec![
                            LArray::from_vec(local_decls).into_obj(),
                            LArray::from_vec(pats).into_obj(),
                            match_type.into_obj(),
                        ],
                    )
                    .map_err(Exception::from_obj)
            },
        )
    })
}

/// `withInPattern x` in `TermElabM`: `withOptions (·.set `_inPattern true) x` (CoreM's
/// `withOptions`: the recording check, then `withOptionsUnrestricted`).
fn with_in_pattern<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> Result<T>) -> Result<T> {
    use slean_core::rt::CoreOps;
    use slean_core::rt::imports as core_lean;
    static IN_PATTERN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["_inPattern"]));
    let core = m.inner().inner();
    let options = core.options().clone();
    let options = if core.ctx().is_recording_deps() {
        lean_calls::lean::core_m::report_violation(options)
    } else {
        lean_calls::lean::data::options::set_bool(options, IN_PATTERN.get().clone(), true)
    };
    let flags = core_lean::option_flags_of_options(&options);
    let diag = flags & slean_core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if core_lean::kernel_is_diagnostics_enabled(&m.inner().inner().env()) != diag {
        m.inner_mut()
            .inner_mut()
            .modify_env(|env| core_lean::kernel_enable_diag(env, diag));
    }
    let (name, default) = core_lean::max_rec_depth_option();
    let max_rec_depth = slean_core::rt::options::get_nat(&options, &name, default);
    let ctx = m.inner().inner().ctx().clone();
    let cold = slean_core::rt::core_m::copy_of(ctx.to_cold())
        .with_options(options)
        .with_max_rec_depth(Nat::small(max_rec_depth));
    let cctx = ctx.with_to_cold(cold).with_option_flags(flags);
    m.with_inner(|meta| meta.map_inner(|c| c.rebind(&cctx)), |m| x(m))
}

/// `withErasedFVars fvarIds k` in `TermElabM`: `k` with the variables erased from the local
/// context and the local instances.
fn with_erased_fvars<T>(
    m: &mut TermM<'_>,
    fvar_ids: LArray<lean_types::lean::expr::FVarId>,
    k: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::LocalInstanceApi;
    let ctx = m.inner().ctx().clone();
    let mut lctx = ctx.lctx().clone();
    for id in fvar_ids.iter() {
        lctx = lean_calls::lean::local_context::erase(lctx, id);
    }
    let insts: Vec<_> = ctx
        .local_instances()
        .iter()
        .filter(|li| {
            let x = lean_calls::lean::expr::fvar_id_bang(li.fvar());
            !fvar_ids.iter().any(|id| fvar_id_eq(id, &x))
        })
        .cloned()
        .collect();
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(ctx, lctx),
        LArray::from_vec(insts),
    );
    tem::with_meta_ctx(m, &ctx, k)
}

/// `main.unpack packed k`: the packed pattern variables redeclared, then `k`.
pub fn unpack(m: &mut TermM<'_>, packed: Expr, k: Obj) -> Result<Obj> {
    unpack_go(m, k, packed, LArray::new())
}

/// `main.unpack.go packed patternVars`.
pub fn unpack_go(
    m: &mut TermM<'_>,
    k: Obj,
    packed: Expr,
    pattern_vars: LArray<Expr>,
) -> Result<Obj> {
    unpack_core(
        m,
        packed,
        pattern_vars,
        &mut |m, pattern_vars, patterns, match_type| {
            Closure::from_obj(k.clone())
                .call(
                    m,
                    vec![
                        pattern_vars.into_obj(),
                        patterns.into_obj(),
                        match_type.into_obj(),
                    ],
                )
                .map_err(Exception::from_obj)
        },
    )
}

type UnpackK<'k> = dyn FnMut(&mut TermM<'_>, LArray<Expr>, LArray<Expr>, Expr) -> Result<Obj> + 'k;

fn unpack_core(
    m: &mut TermM<'_>,
    packed: Expr,
    pattern_vars: LArray<Expr>,
    k: &mut UnpackK<'_>,
) -> Result<Obj> {
    match packed.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } => {
            let (n, d, b) = (binder_name.clone(), binder_type.clone(), body.clone());
            let d = lean_calls::lean::meta::transform::erase_inaccessible_annotations(
                m.inner_mut().inner_mut(),
                d,
            )?;
            let d = lean_calls::lean::meta::transform::erase_pattern_ref_annotations(
                m.inner_mut().inner_mut(),
                d,
            )?;
            let kind = lean_calls::lean::local_context::of_binder_name(&n);
            with_local_decl_t(
                m,
                n,
                lean_types::lean::expr::BinderInfo::Default as u8,
                d,
                kind,
                move |m, pattern_var| {
                    let b = lean_calls::lean::expr::instantiate1(&b, &pattern_var);
                    unpack_core(m, b, pattern_vars.push(pattern_var), k)
                },
            )
        }
        _ => {
            let r = unpack_match_type_patterns(packed);
            let (match_type, patterns) = (r.fst().clone(), r.snd().clone());
            let match_type = lean_calls::lean::meta::transform::erase_inaccessible_annotations(
                m.inner_mut().inner_mut(),
                match_type,
            )?;
            let match_type = lean_calls::lean::meta::transform::erase_pattern_ref_annotations(
                m.inner_mut().inner_mut(),
                match_type,
            )?;
            let mut ps = Vec::with_capacity(patterns.len());
            for p in patterns.iter() {
                ps.push(compiled::save_pattern_info(m, p.clone())?);
            }
            k(m, pattern_vars, LArray::from_vec(ps), match_type)
        }
    }
}

/// `withDepElimPatterns patternVarDecls ps matchType k`.
pub fn with_dep_elim_patterns(
    m: &mut TermM<'_>,
    pattern_var_decls: LArray<PatternVarDecl>,
    ps: LArray<Expr>,
    match_type: Expr,
    k: Obj,
) -> Result<Obj> {
    main(m, pattern_var_decls, ps, match_type, k)
}

// ------------------------------------------------------------------ clearing, equations

/// `withToClear toClear type k`: `k` with the variables of `toClear` that nothing depends on
/// cleared.
pub fn with_to_clear(
    m: &mut TermM<'_>,
    to_clear: LArray<lean_types::lean::expr::FVarId>,
    ty: Expr,
    k: Obj,
) -> Result<Obj> {
    let run_k = |m: &mut TermM<'_>| {
        Closure::from_obj(k.clone())
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    };
    if to_clear.is_empty() {
        return run_k(m);
    }
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::LocalInstanceApi;
    let to_clear = lean_calls::lean::meta::basic::sort_f_var_ids(m.inner_mut(), to_clear)?;
    let tc2 = to_clear.clone();
    trace_match(m, move || {
        let xs: Vec<Expr> = tc2
            .iter()
            .map(|x| lean_calls::lean::expr::mk_f_var(x.clone()))
            .collect();
        mcat(mtext(">> toClear "), msg_of_exprs(&LArray::from_vec(xs)))
    })?;
    let ctx = m.inner().ctx().clone();
    let mut lctx = ctx.lctx().clone();
    let mut local_insts = ctx.local_instances().clone();
    let decls: Vec<lean_types::lean::local_context::LocalDecl> = Vec::new();
    let _ = decls;
    let to_clear_rev: Vec<_> = to_clear.iter().cloned().collect();
    for fvar_id in to_clear_rev.iter().rev() {
        if !compiled::expr_depends_on_at_with_to_clear(m, ty.clone(), fvar_id.clone())? {
            // `lctx.anyM fun localDecl => pure (localDecl.fvarId != fvarId) <&&> localDeclDependsOn ..`
            let mut any = false;
            for decl in lctx_decls(&lctx) {
                let id = lean_calls::lean::local_context::fvar_id(&decl);
                if !fvar_id_eq(&id, fvar_id)
                    && compiled::local_decl_depends_on_at_with_to_clear(
                        m,
                        decl.clone(),
                        fvar_id.clone(),
                        true,
                    )?
                {
                    any = true;
                    break;
                }
            }
            if !any {
                lctx = lean_calls::lean::local_context::erase(lctx, fvar_id);
                let kept: Vec<_> = local_insts
                    .iter()
                    .filter(|li| {
                        let x = lean_calls::lean::expr::fvar_id_bang(li.fvar());
                        !fvar_id_eq(&x, fvar_id)
                    })
                    .cloned()
                    .collect();
                local_insts = LArray::from_vec(kept);
            }
        }
    }
    let ctx =
        MetaContextApi::with_local_instances(MetaContextApi::with_lctx(ctx, lctx), local_insts);
    tem::with_meta_ctx(m, &ctx, run_k)
}

/// The declarations of a local context, in order (`lctx.anyM`'s traversal: `decls.anyM` over the
/// persistent array, skipping the erased slots).
fn lctx_decls(
    lctx: &lean_types::lean::local_context::LocalContext,
) -> Vec<lean_types::lean::local_context::LocalDecl> {
    use lean_types::lean::local_context::LocalContextApi;
    let decls = lean_calls::lean::data::persistent_array::to_array(lctx.decls());
    decls.iter().filter_map(|d| d.get().cloned()).collect()
}

/// `withEqs discrs patterns k`: `k` with an equation `h : discr = pattern` per discriminant
/// annotated with `h :`.
pub fn with_eqs(
    m: &mut TermM<'_>,
    discrs: LArray<Discr>,
    patterns: LList<Pattern>,
    k: Obj,
) -> Result<Obj> {
    with_eqs_go(m, discrs, k, Nat::from_u64(0), patterns, LArray::new())
}

/// `withEqs.go i ps eqs`.
pub fn with_eqs_go(
    m: &mut TermM<'_>,
    discrs: LArray<Discr>,
    k: Obj,
    i: Nat,
    ps: LList<Pattern>,
    eqs: LArray<Expr>,
) -> Result<Obj> {
    use lean_types::containers::ListView;
    let (p, rest) = match ps.view() {
        ListView::Nil => {
            return Closure::from_obj(k)
                .call(m, vec![eqs.into_obj()])
                .map_err(Exception::from_obj);
        }
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    let idx = nat_usize_m(&i);
    let Some(discr) = discrs.get(idx).cloned() else {
        return Closure::from_obj(k)
            .call(m, vec![eqs.into_obj()])
            .map_err(Exception::from_obj);
    };
    let next = Nat::from_u64(idx as u64 + 1);
    if let Some(h) = discr.h_q().get().cloned() {
        let p_expr = lean_calls::lean::meta::r#match::basic::to_expr(m.inner_mut(), p, false)?;
        let ty = lean_calls::lean::meta::app_builder::mk_eq_h_eq(
            m.inner_mut(),
            discr.expr().clone(),
            p_expr,
        )?;
        let n = lean_calls::init::prelude::get_id(&h);
        with_local_decl_t(
            m,
            n,
            lean_types::lean::expr::BinderInfo::Default as u8,
            ty,
            lean_types::lean::local_context::LocalDeclKind::Default as u8,
            move |m, eq| {
                lean_calls::lean::elab::term::term_elab_m::add_term_info_prime(
                    m,
                    h,
                    eq.clone(),
                    LOption::none(),
                    LOption::none(),
                    Name::anonymous(),
                    true,
                    false,
                )?;
                with_eqs_go(m, discrs, k, next, rest, eqs.push(eq))
            },
        )
    } else {
        with_eqs_go(m, discrs, k, next, rest, eqs)
    }
}

/// `getIndexToInclude? discr pathToIndex`: the index of the discriminant's type at the path.
pub fn get_index_to_include_q(
    m: &mut TermM<'_>,
    discr: Expr,
    path_to_index: &LList<Nat>,
) -> Result<LOption<Expr>> {
    let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), discr)?;
    get_index_to_include_go(m.inner_mut(), ty, path_to_index)
}

/// `getIndexToInclude?.go e path`.
pub fn get_index_to_include_go(
    m: &mut MetaM<'_>,
    e: Expr,
    path: &LList<Nat>,
) -> Result<LOption<Expr>> {
    use lean_types::containers::ListView;
    match path.view() {
        ListView::Nil => Ok(LOption::some(e)),
        ListView::Cons { head, tail } => {
            let e = lean_calls::lean::meta::basic::whnf_d(m, e)?;
            let i = nat_usize_m(head);
            let n = nat_usize_m(&lean_calls::lean::expr::get_app_num_args(&e));
            if !(matches!(e.view(), ExprView::App { .. }) && i < n) {
                return Ok(LOption::none());
            }
            let a = app_args(&e)[i].clone();
            get_index_to_include_go(m, a, tail)
        }
    }
}

// ------------------------------------------------------------------------------ generalization

/// `generalize discrs matchType altViews generalizing?`: the variables depending on the
/// discriminants added as new discriminants (and pattern variables), when the match type stays
/// type correct.
pub fn generalize(
    m: &mut TermM<'_>,
    discrs: LArray<Discr>,
    match_type: Expr,
    alt_views: LArray<MatchAltView>,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
) -> Result<GeneralizeResult> {
    use lean_containers::TreeSetExt;
    use lean_types::BoxedApi;
    let gen_ = match generalizing_q.get() {
        Some(g) => g.get(),
        None => true,
    };
    let unchanged = |discrs, match_type, alt_views| {
        GeneralizeResult::mk(discrs, LArray::new(), match_type, alt_views, false)
    };
    if !gen_ {
        return Ok(unchanged(discrs, match_type, alt_views));
    }
    let discr_exprs: LArray<Expr> =
        LArray::from_vec(discrs.iter().map(|d| d.expr().clone()).collect());
    let ys_fvar_ids = lean_calls::lean::meta::generalize_vars::get_f_vars_to_generalize(
        m.inner_mut(),
        &discr_exprs,
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        true,
    )?;
    if ys_fvar_ids.is_empty() {
        return Ok(unchanged(discrs, match_type, alt_views));
    }
    let ys: LArray<Expr> = LArray::from_vec(
        ys_fvar_ids
            .iter()
            .map(|y| lean_calls::lean::expr::mk_f_var(y.clone()))
            .collect(),
    );
    let (ctx, ds, ty) = telescope_ctx(m.inner_mut(), |mm, k| {
        lean_calls::lean::meta::basic::forall_bounded_telescope_imp::<Obj>(
            mm,
            match_type.clone(),
            LOption::some(Nat::from_u64(discrs.len() as u64)),
            k,
            false,
            false,
        )
    })?;
    let match_type2 = m.inner_mut().with_ctx(&ctx, |mm| -> Result<Expr> {
        let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
            mm,
            &ys,
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        )?;
        let (mut discrs2, mut ds2) = (Vec::new(), Vec::new());
        for (di, d) in discr_exprs.iter().zip(ds.iter()) {
            if is_fvar(di) {
                discrs2.push(di.clone());
                ds2.push(d.clone());
            }
        }
        let ty = lean_calls::lean::expr::replace_f_vars(
            &ty,
            &LArray::from_vec(discrs2),
            &LArray::from_vec(ds2),
        );
        lean_calls::lean::meta::basic::mk_forall_f_vars(
            mm,
            &ds,
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        )
    })?;
    if !lean_calls::lean::meta::check::is_type_correct(m.inner_mut(), match_type2.clone())? {
        return Ok(unchanged(discrs, match_type, alt_views));
    }
    let mut new_discrs: Vec<Discr> = discrs.iter().cloned().collect();
    new_discrs.extend(ys.iter().map(|y| Discr::mk(y.clone(), LOption::none())));
    let mut new_alt_views = Vec::with_capacity(alt_views.len());
    for alt_view in alt_views.iter() {
        let pattern_vars =
            lean_calls::lean::elab::pattern_var::get_patterns_vars(m, alt_view.patterns())?;
        // `ys.foldrM (init := #[])`: from the last variable to the first.
        let mut ys_user_names: Vec<Name> = Vec::new();
        for y in ys.iter().collect::<Vec<_>>().into_iter().rev() {
            let y_decl = lean_calls::lean::meta::basic::f_var_id_get_decl(
                m.inner_mut(),
                lean_calls::lean::expr::fvar_id_bang(y),
            )?;
            let mut y_user_name = lean_calls::lean::local_context::user_name(&y_decl);
            if ys_user_names.iter().any(|n| name_beq(n, &y_user_name)) {
                y_user_name = lean_calls::lean::core_m::mk_fresh_user_name(
                    m.inner_mut().inner_mut(),
                    y_user_name,
                )?;
            } else if pattern_vars
                .iter()
                .any(|x| name_beq(&lean_calls::init::prelude::get_id(x), &y_user_name))
            {
                y_user_name = lean_calls::lean::core_m::mk_fresh_user_name(
                    m.inner_mut().inner_mut(),
                    y_user_name,
                )?;
            }
            ys_user_names.push(y_user_name);
        }
        let r = {
            use slean_core::rt::CoreOps;
            m.inner().inner().ref_()
        };
        let ys_ids: Vec<Syntax> = ys_user_names
            .into_iter()
            .rev()
            .map(|n| {
                lean_calls::init::meta::defs::mk_ident_from(&r, n, false)
                    .raw()
                    .clone()
            })
            .collect();
        let mut patterns: Vec<Syntax> = alt_view.patterns().iter().cloned().collect();
        patterns.extend(ys_ids);
        new_alt_views.push(alt_view.clone().with_patterns(LArray::from_vec(patterns)));
    }
    Ok(GeneralizeResult::mk(
        LArray::from_vec(new_discrs),
        ys_fvar_ids,
        match_type2,
        LArray::from_vec(new_alt_views),
        true,
    ))
}

/// `elabMatchAltViews generalizing? discrs matchType altViews`: the alternatives elaborated, the
/// discriminants refined as needed (the refinement loop stays compiled).
pub fn elab_match_alt_views(
    m: &mut TermM<'_>,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
    discrs: LArray<Discr>,
    match_type: Expr,
    alt_views: LArray<MatchAltView>,
) -> Result<AltsResult> {
    compiled::elab_match_alt_views_r_loop(
        m,
        generalizing_q,
        discrs,
        LArray::new(),
        match_type,
        alt_views,
        LOption::none(),
    )
}

/// `elabMatchAltViews`' result: the discriminants, the match type, the alternatives and whether they
/// were refined.
type AltsResult =
    Prod<LArray<Discr>, Prod<Expr, Prod<LArray<Prod<AltLHS, Expr>>, lean_types::Boxed<bool>>>>;

type SavedFirst = Prod<lean_types::lean::elab::term::term_elab_m::TermSavedState, Exception>;

/// `elabMatchAltViews.throwEx p`: the saved state restored (with its info trees), then the
/// exception.
pub fn throw_ex(m: &mut TermM<'_>, p: SavedFirst) -> Result<Obj> {
    lean_calls::lean::elab::term::term_elab_m::restore(m, p.fst().clone(), true)?;
    Err(p.snd().clone())
}

/// `elabMatchAltViews.updateFirst first? ex`: the first error with the state it was raised in.
pub fn update_first(
    m: &mut TermM<'_>,
    first_q: LOption<SavedFirst>,
    ex: Exception,
) -> Result<SavedFirst> {
    match first_q.get() {
        None => {
            let s = lean_calls::lean::elab::term::term_elab_m::save_state(m)?;
            Ok(Prod::new(s, ex))
        }
        Some(first) => Ok(first.clone()),
    }
}

/// `elabMatchAltViews.containsFVar es fvarId`.
pub fn contains_fvar(es: &LArray<Expr>, fvar_id: &lean_types::lean::expr::FVarId) -> bool {
    es.iter().any(|e| match e.view() {
        ExprView::Fvar { fvar_id: x } => fvar_id_eq(x, fvar_id),
        _ => false,
    })
}

/// `elabMatchAltViews.collectDeps indices discrs`: the indices, with the variables the
/// discriminants' types depend on that depend on them.
pub fn collect_deps(
    m: &mut TermM<'_>,
    indices: &LArray<Expr>,
    discrs: &LArray<Expr>,
) -> Result<LArray<Expr>> {
    use lean_containers::TreeSetExt;
    use lean_types::lean::util::collect_f_vars::{State as CollectState, StateApi as _};
    let mut s: CollectState = lean_calls::lean::util::collect_f_vars::DEFAULT
        .get()
        .clone();
    for discr in discrs.iter() {
        let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), discr.clone())?;
        let ty = instantiate_mvars_meta(m.inner_mut(), ty);
        s = lean_calls::lean::util::collect_f_vars::collect_f_vars(s, ty);
    }
    let (indices_fvar, indices_non_fvar): (Vec<Expr>, Vec<Expr>) =
        indices.iter().cloned().partition(is_fvar);
    let indices_fvar: Vec<lean_types::lean::expr::FVarId> = indices_fvar
        .iter()
        .map(lean_calls::lean::expr::fvar_id_bang)
        .collect();
    let mut to_add: Vec<lean_types::lean::expr::FVarId> = Vec::new();
    let fvar_set: Vec<lean_types::lean::expr::FVarId> =
        s.fvar_set().foldl(Vec::new(), |mut v, x| {
            v.push(x.clone());
            v
        });
    for fvar_id in fvar_set.iter() {
        if !(contains_fvar(discrs, fvar_id) || contains_fvar(indices, fvar_id)) {
            let local_decl =
                lean_calls::lean::meta::basic::f_var_id_get_decl(m.inner_mut(), fvar_id.clone())?;
            for index_fvar_id in indices_fvar.iter() {
                if compiled::local_decl_depends_on_at_with_to_clear(
                    m,
                    local_decl.clone(),
                    index_fvar_id.clone(),
                    true,
                )? {
                    to_add.push(fvar_id.clone());
                }
            }
        }
    }
    let mut all = indices_fvar;
    all.extend(to_add);
    let indices_fvar =
        lean_calls::lean::meta::basic::sort_f_var_ids(m.inner_mut(), LArray::from_vec(all))?;
    let mut out: Vec<Expr> = indices_fvar
        .iter()
        .map(|x| lean_calls::lean::expr::mk_f_var(x.clone()))
        .collect();
    out.extend(indices_non_fvar);
    Ok(LArray::from_vec(out))
}

/// `elabMatchAltViews.updateMatchType indices matchType`: the match type abstracted over the new
/// discriminants (type checked).
pub fn update_match_type(
    m: &mut TermM<'_>,
    indices: &LArray<Expr>,
    match_type: Expr,
) -> Result<Expr> {
    let mut match_type = match_type;
    for index in indices.iter().collect::<Vec<_>>().into_iter().rev() {
        let index_type = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), index.clone())?;
        let match_type_body = lean_calls::lean::meta::k_abstract::kabstract(
            m.inner_mut(),
            match_type,
            index.clone(),
            lean_types::init::meta_types::Occurrences::all(),
        )?;
        let user_name = mk_user_name_for(m, index.clone())?;
        match_type = lean_calls::lean::expr::mk_forall(
            user_name,
            lean_types::lean::expr::BinderInfo::Default as u8,
            index_type,
            match_type_body,
        );
    }
    lean_calls::lean::meta::check::meta_check(
        m.inner_mut(),
        match_type.clone(),
        lean_types::init::meta_types::TransparencyMode::All as u8,
    )?;
    Ok(match_type)
}

/// `mkMatcher input`.
pub fn mk_matcher(
    m: &mut TermM<'_>,
    input: lean_types::lean::meta::r#match::r#match::MkMatcherInput,
) -> Result<lean_types::lean::meta::r#match::basic::MatcherResult> {
    lean_calls::lean::meta::r#match::r#match::mk_matcher(m.inner_mut(), input)
}

/// `mkRedundantAlternativeMsg altName? altMsg?`.
pub fn mk_redundant_alternative_msg(
    alt_name_q: LOption<Name>,
    alt_msg_q: LOption<MessageData>,
) -> MessageData {
    let alt_name = match alt_name_q.get() {
        Some(n) => mcat(
            mcat(mtext(" '"), lean_calls::lean::message::of_name(n.clone())),
            mtext("'"),
        ),
        None => mtext(""),
    };
    let alt_msg = match alt_msg_q.get() {
        Some(msg) => mcat(
            lean_calls::lean::message::indent_d(msg.clone()),
            mtext("\n"),
        ),
        None => mtext(" this pattern "),
    };
    mcat(
        mcat(
            mcat(
                mcat(mtext("Redundant alternative"), alt_name),
                mtext(": Any expression matching"),
            ),
            alt_msg,
        ),
        mtext("will match one of the preceding alternatives"),
    )
}

/// `instantiateAltLHSs lhss`: the left-hand sides with their metavariables instantiated
/// (postponing, then reporting, the ones that remain).
pub fn instantiate_alt_lhss(m: &mut TermM<'_>, lhss: LArray<AltLHS>) -> Result<LList<AltLHS>> {
    let mut out = Vec::with_capacity(lhss.len());
    for alt_lhs in lhss.iter() {
        let alt_lhs = lean_calls::lean::meta::r#match::basic::instantiate_alt_lhsm_vars(
            m.inner_mut(),
            alt_lhs.clone(),
        )?;
        let r = alt_lhs.r#ref().clone();
        let a2 = alt_lhs.clone();
        tem::with_ref(m, &r, move |m| -> Result<()> {
            use lean_types::expr_data::ExprDataApi;
            let decls: Vec<_> = a2.fvar_decls().iter().cloned().collect();
            for d in decls.iter() {
                if lean_calls::lean::local_context::has_expr_m_var(d) {
                    tem::try_postpone(m)?;
                    let d = d.clone();
                    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
                        0,
                        move |m, _| {
                            let ty = lean_calls::lean::local_context::r_type(&d);
                            lean_calls::lean::elab::synthetic_m_vars::run_pending_tactics_at(
                                m,
                                ty.clone(),
                            )
                            .map_err(|e| e.into_obj())?;
                            let ty2 = instantiate_mvars_meta(m.inner_mut(), ty.clone());
                            if ty2.has_expr_mvar() {
                                let msg = mcat(
                                    slean_core::m!(
                                        "Invalid match expression: The type of pattern variable '",
                                        lean_calls::lean::local_context::to_expr(d.clone()),
                                        "' contains metavariables:"
                                    ),
                                    lean_calls::lean::message::indent_expr(ty),
                                );
                                return tem::throw_mvar_error(m, msg).map_err(|e| e.into_obj());
                            }
                            Ok(Obj::boxed(0))
                        },
                    );
                    compiled::with_existing_local_decls_at_report_matcher_result_errors(
                        m,
                        a2.fvar_decls().clone(),
                        k.into_obj(),
                    )?;
                }
            }
            for p in a2.patterns().iter() {
                let pi = lean_calls::lean::meta::r#match::basic::instantiate_pattern_m_vars(
                    m.inner_mut(),
                    p.clone(),
                )?;
                if lean_calls::lean::meta::r#match::basic::has_expr_m_var(&pi) {
                    tem::try_postpone(m)?;
                    let p = p.clone();
                    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
                        0,
                        move |m, _| {
                            let e = lean_calls::lean::meta::r#match::basic::to_expr(
                                m.inner_mut(),
                                p.clone(),
                                false,
                            )
                            .map_err(|e| e.into_obj())?;
                            let msg = mcat(
                                mtext(
                                    "Invalid match expression: This pattern contains metavariables:",
                                ),
                                lean_calls::lean::message::indent_expr(e),
                            );
                            tem::throw_mvar_error(m, msg).map_err(|e| e.into_obj())
                        },
                    );
                    compiled::with_existing_local_decls_at_report_matcher_result_errors(
                        m,
                        a2.fvar_decls().clone(),
                        k.into_obj(),
                    )?;
                }
            }
            Ok(())
        })?;
        out.push(alt_lhs);
    }
    Ok(LList::from_vec(out))
}

static TERM_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["term"]));

/// `elabMatchAux generalizing? discrStxs altViews matchOptMotive expectedType`.
pub fn elab_match_aux(
    m: &mut TermM<'_>,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
    discr_stxs: LArray<Syntax>,
    alt_views: LArray<MatchAltView>,
    match_opt_motive: Syntax,
    expected_type: Expr,
) -> Result<Expr> {
    use lean_types::BoxedApi;
    use lean_types::lean::meta::r#match::basic::MatcherResultApi;
    let mut generalizing_q = generalizing_q;
    if !is_none_stx(&match_opt_motive) {
        if generalizing_q.get().map(|g| g.get()) == Some(true) {
            return throw_error_m(
                m,
                mtext(
                    "The '(generalizing := true)' parameter is not supported when the 'match' motive is explicitly provided",
                ),
            );
        }
        generalizing_q = LOption::some(lean_types::Boxed::new(false));
    }
    let (ds, mo, av, ex, gq) = (
        discr_stxs.clone(),
        match_opt_motive.clone(),
        alt_views.clone(),
        expected_type.clone(),
        generalizing_q.clone(),
    );
    let body = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
        let r = elab_match_aux_body(m, &ds, &mo, av.clone(), ex.clone(), gq.clone());
        r.map(|v| v.into_obj()).map_err(|e| e.into_obj())
    });
    let r = tem::commit_if_did_not_postpone(m, body.into_obj())?;
    type Body = Prod<
        LArray<Discr>,
        Prod<Expr, Prod<LList<AltLHS>, Prod<lean_types::Boxed<bool>, LArray<Expr>>>>,
    >;
    let r = Body::from_obj(r);
    let discrs = r.fst().clone();
    let match_type = r.snd().fst().clone();
    let alt_lhss = r.snd().snd().fst().clone();
    let is_dep = r.snd().snd().snd().fst().get();
    let rhss = r.snd().snd().snd().snd().clone();
    let unit_r = if is_dep {
        LOption::none()
    } else {
        lean_calls::lean::elab::r#match::is_match_unit_q(m.inner_mut(), &alt_lhss, &rhss)?
    };
    if let Some(r) = unit_r.get() {
        return Ok(r.clone());
    }
    let num_discrs = discrs.len();
    let matcher_name =
        lean_calls::lean::elab::term::term_elab_m::mk_aux_name(m, MATCH_NAME.get().clone())?;
    use lean_types::lean::meta::r#match::r#match::{MkMatcherInput, MkMatcherInputApi};
    use lean_types::lean::meta::r#match::matcher_info::{DiscrInfo, DiscrInfoApi};
    let discr_infos: Vec<DiscrInfo> = discrs
        .iter()
        .map(|d| {
            let h_name = match d.h_q().get() {
                Some(h) => LOption::some(lean_calls::init::prelude::get_id(h)),
                None => LOption::none(),
            };
            DiscrInfo::mk(h_name)
        })
        .collect();
    let input = MkMatcherInput::mk(
        matcher_name,
        match_type.clone(),
        LArray::from_vec(discr_infos),
        alt_lhss.clone(),
        LOption::none(),
    );
    let matcher_result = mk_matcher(m, input)?;
    lean_calls::lean::elab::r#match::report_matcher_result_errors(
        m,
        &alt_lhss,
        matcher_result.clone(),
    )?;
    Closure::from_obj(matcher_result.add_matcher().clone())
        .call(m.inner_mut(), Vec::new())
        .map_err(Exception::from_obj)?;
    let (ctx, xs, body) = telescope_ctx(m.inner_mut(), |mm, k| {
        lean_calls::lean::meta::basic::forall_bounded_telescope_imp::<Obj>(
            mm,
            match_type.clone(),
            LOption::some(Nat::from_u64(num_discrs as u64)),
            k,
            false,
            false,
        )
    })?;
    let motive = m.inner_mut().with_ctx(&ctx, |mm| {
        lean_calls::lean::meta::basic::mk_lambda_f_vars(
            mm,
            &xs,
            body,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        )
    })?;
    let r = lean_calls::lean::expr::mk_app(matcher_result.matcher().clone(), motive);
    let discr_exprs: Vec<Expr> = discrs.iter().map(|d| d.expr().clone()).collect();
    let r = lean_calls::lean::expr::mk_app_n(r, &LArray::from_vec(discr_exprs));
    let r = lean_calls::lean::expr::mk_app_n(r, &rhss);
    let r2 = r.clone();
    trace_match(m, move || slean_core::m!("result: ", r2))?;
    Ok(r)
}

/// The `commitIfDidNotPostpone` block of `elabMatchAux`.
fn elab_match_aux_body(
    m: &mut TermM<'_>,
    discr_stxs: &LArray<Syntax>,
    match_opt_motive: &Syntax,
    alt_views: LArray<MatchAltView>,
    expected_type: Expr,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
) -> Result<Obj> {
    use lean_types::BoxedApi;
    let r = elab_match_type_and_discrs(m, discr_stxs, match_opt_motive, alt_views, expected_type)?;
    let (discrs, match_type, is_dep, alt_views) = (
        r.discrs().clone(),
        r.match_type().clone(),
        r.is_dep(),
        r.alts().clone(),
    );
    let k = LList::from_vec(vec![TERM_KIND.get().clone()]);
    let action = Closure::from_fn(2, move |args| {
        let mut it = args.into_iter();
        let ctx = lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
        let st = lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
        compiled::expand_macros_in_patterns(&k, alt_views.clone(), &ctx, st).into_obj()
    });
    let match_alts = LArray::<MatchAltView>::from_obj(compiled::lift_macro_m_at_elab_match_aux(
        m,
        action.into_obj(),
    )?);
    let mt2 = match_type.clone();
    trace_match(m, move || slean_core::m!("matchType: ", mt2))?;
    let r = elab_match_alt_views(m, generalizing_q, discrs, match_type, match_alts)?;
    let discrs = r.fst().clone();
    let match_type = r.snd().fst().clone();
    let alts = r.snd().snd().fst().clone();
    let refined = r.snd().snd().snd().get();
    let is_dep = is_dep || refined;
    lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_using_default(m)?;
    let rhss: Vec<Expr> = alts.iter().map(|a| a.snd().clone()).collect();
    let match_type = instantiate_mvars_meta(m.inner_mut(), match_type);
    let lhss: Vec<AltLHS> = alts.iter().map(|a| a.fst().clone()).collect();
    let alt_lhss = instantiate_alt_lhss(m, LArray::from_vec(lhss))?;
    let r = Prod::new(
        discrs,
        Prod::new(
            match_type,
            Prod::new(
                alt_lhss,
                Prod::new(lean_types::Boxed::new(is_dep), LArray::from_vec(rhss)),
            ),
        ),
    );
    Ok(r.into_obj())
}

/// `getDiscrs matchStx`.
pub fn get_discrs(match_stx: &Syntax) -> LArray<Syntax> {
    sep_elems(&get_args(&arg(match_stx, 3)))
}

/// `getMatchOptMotive matchStx`.
pub fn get_match_opt_motive(match_stx: &Syntax) -> Syntax {
    arg(match_stx, 2)
}

/// `waitExpectedType expectedType?`.
pub fn wait_expected_type(m: &mut TermM<'_>, expected_type_q: LOption<Expr>) -> Result<Expr> {
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    match expected_type_q.get() {
        Some(e) => Ok(e.clone()),
        None => lean_calls::lean::meta::basic::mk_fresh_type_m_var(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural as u8,
            Name::anonymous(),
        ),
    }
}

/// `tryPostponeIfDiscrTypeIsMVar matchStx`: postpones when a discriminant's type is not known yet
/// (when the user gave no motive).
pub fn try_postpone_if_discr_type_is_mvar(m: &mut TermM<'_>, match_stx: &Syntax) -> Result<()> {
    if is_none_stx(&get_match_opt_motive(match_stx)) {
        let discrs = get_discrs(match_stx);
        for discr in discrs.iter() {
            let term = arg(discr, 1);
            let d = tem::elab_term(m, term, LOption::none(), true, true)?;
            let d_type = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), d.clone())?;
            let dt2 = d_type.clone();
            if slean_core::rt::trace::is_tracing_enabled_for(
                slean_core::rt::trace::TraceM::trace_core(m),
                ELAB_MATCH.get(),
            ) {
                let dt = instantiate_mvars_meta(m.inner_mut(), dt2);
                let msg = slean_core::m!("discr ", d, " : ", dt);
                slean_core::rt::trace::add_trace(m, ELAB_MATCH.get(), msg)?;
            }
            tem::try_postpone_if_mvar(m, d_type)?;
        }
    }
    Ok(())
}

/// `waitExpectedTypeAndDiscrs matchStx expectedType?`.
pub fn wait_expected_type_and_discrs(
    m: &mut TermM<'_>,
    match_stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    try_postpone_if_discr_type_is_mvar(m, match_stx)?;
    match expected_type_q.get() {
        Some(e) => Ok(e.clone()),
        None => lean_calls::lean::meta::basic::mk_fresh_type_m_var(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural as u8,
            Name::anonymous(),
        ),
    }
}

/// `elabMatchCore stx expectedType?`.
pub fn elab_match_core(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let expected_type = wait_expected_type_and_discrs(m, &stx, expected_type_q)?;
    let discr_stxs = get_discrs(&stx);
    let gen_q = compiled::get_match_generalizing_q(stx.clone());
    let alt_views = get_match_alts(&LList::from_vec(vec![TERM_KIND.get().clone()]), stx.clone());
    let match_opt_motive = get_match_opt_motive(&stx);
    elab_match_aux(
        m,
        gen_q,
        discr_stxs,
        alt_views,
        match_opt_motive,
        expected_type,
    )
}

/// `isPatternVar stx`: an identifier that does not resolve to a constructor or a `match_pattern`
/// function.
pub fn is_pattern_var(m: &mut TermM<'_>, stx: Syntax) -> Result<bool> {
    use lean_types::lean::declaration::ConstantInfoView;
    match tem::resolve_id_q(m, stx.clone(), LString::new("pattern"), false)?.get() {
        None => Ok(is_atomic_ident(&stx)),
        Some(f) => match f.view() {
            ExprView::Const { decl_name, .. } => {
                let env = env_of(m);
                let info = lean_calls::lean::environment::environment_find_q_(
                    env.clone(),
                    decl_name.clone(),
                    false,
                );
                match info.get().map(|i| i.view()) {
                    Some(ConstantInfoView::CtorInfo { .. }) => Ok(false),
                    Some(_) => Ok(!lean_calls::lean::meta::r#match::match_pattern_attr::has_match_pattern_attribute(
                        env.clone(),
                        decl_name.clone(),
                    )),
                    None => Ok(is_atomic_ident(&stx)),
                }
            }
            _ => Ok(is_atomic_ident(&stx)),
        },
    }
}

/// `isPatternVar.isAtomicIdent stx`.
pub fn is_atomic_ident(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Ident { val, .. } => lean_calls::lean::data::name::is_atomic(
            &lean_calls::init::prelude::erase_macro_scopes(val),
        ),
        _ => false,
    }
}

static TERM_MATCH_DISCR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));

/// `elabMatch`: `match x with | y => rhs` with a pattern variable `y` is a `let`; the rest is
/// `elabMatchDefault`.
pub fn elab_match(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    // `(match $discr:term with | $y:ident => $rhs)`
    let simple = (|| {
        if !is_of_kind(&stx, TERM_MATCH.get()) {
            return None;
        }
        if !is_node_of_null(&arg(&stx, 1), 0) || !is_node_of_null(&arg(&stx, 2), 0) {
            return None;
        }
        let discrs = arg(&stx, 3);
        if !is_node_of_null(&discrs, 1) {
            return None;
        }
        let d = arg(&discrs, 0);
        if !is_of_kind(&d, TERM_MATCH_DISCR.get()) || !is_node_of_null(&arg(&d, 0), 0) {
            return None;
        }
        let alts = arg(&stx, 5);
        if !is_of_kind(&alts, TERM_MATCH_ALTS.get()) {
            return None;
        }
        let alts0 = arg(&alts, 0);
        if !is_node_of_null(&alts0, 1) {
            return None;
        }
        let alt = arg(&alts0, 0);
        if !is_of_kind(&alt, TERM_MATCH_ALT.get()) {
            return None;
        }
        let lhs = arg(&alt, 1);
        if !is_node_of_null(&lhs, 1) {
            return None;
        }
        let pats = arg(&lhs, 0);
        if !is_node_of_null(&pats, 1) {
            return None;
        }
        let y = arg(&pats, 0);
        if !is_of_kind(&y, IDENT.get()) {
            return None;
        }
        Some((arg(&d, 1), y, arg(&alt, 3)))
    })();
    if let Some((discr, y, rhs)) = simple {
        if is_pattern_var(m, y.clone())? {
            return compiled::expand_simple_match(
                m,
                stx,
                lean_types::init::prelude::TSyntax::mk(discr),
                lean_types::init::prelude::TSyntax::mk(y),
                lean_types::init::prelude::TSyntax::mk(rhs),
                expected_type_q,
            );
        }
    }
    elab_match_default(m, stx, expected_type_q)
}

/// `elabMatch.elabMatchDefault stx expectedType?`.
pub fn elab_match_default(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let s2 = stx.clone();
    let action = Closure::from_fn(2, move |args| {
        let mut it = args.into_iter();
        let ctx = lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
        let st = lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
        lean_calls::lean::elab::binders_util::expand_match_alts_q(s2.clone(), &ctx, st).into_obj()
    });
    let r = LOption::<Syntax>::from_obj(compiled::lift_macro_m_at_elab_match_aux(
        m,
        action.into_obj(),
    )?);
    if let Some(stx_new) = r.get().cloned() {
        return with_macro_expansion_t(m, stx.clone(), stx_new.clone(), |m| {
            tem::elab_term(m, stx_new, expected_type_q, true, true)
        });
    }
    if let Some(stx_new) = compiled::expand_non_atomic_discrs_q(m, stx.clone())?
        .get()
        .cloned()
    {
        return with_macro_expansion_t(m, stx.clone(), stx_new.clone(), |m| {
            tem::elab_term(m, stx_new, expected_type_q, true, true)
        });
    }
    let discrs = get_discrs(&stx);
    let match_opt_motive = get_match_opt_motive(&stx);
    if !is_none_stx(&match_opt_motive) && discrs.iter().any(|d| !is_none_stx(&arg(d, 0))) {
        let mo = match_opt_motive.clone();
        return tem::with_ref(m, &mo, |m| {
            throw_error_m(
                m,
                mtext(
                    "match motive should not be provided when discriminants with equality proofs are used",
                ),
            )
        });
    }
    elab_match_core(m, stx, expected_type_q)
}

/// `withMacroExpansion beforeStx afterStx x` in `TermElabM`: `x` with the expansion on the macro
/// stack, under a macro-expansion info node.
fn with_macro_expansion_t<T>(
    m: &mut TermM<'_>,
    before: Syntax,
    after: Syntax,
    x: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoApi, MacroExpansionInfo, MacroExpansionInfoApi,
    };
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let lctx = MetaContextApi::lctx(m.inner().ctx()).clone();
    let (b2, a2) = (before.clone(), after.clone());
    crate::info_tree::main::with_info_context(
        m,
        move |m| {
            let ctx = m.ctx().clone();
            let stack = LList::cons(MacroStackElem::mk(before, after), ctx.macro_stack().clone());
            let ctx = TermContextApi::with_macro_stack(ctx, stack);
            m.with_ctx(&ctx, |m| x(m))
        },
        move |_| {
            Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                lctx, b2, a2,
            )))
        },
    )
}

static BY_TACTIC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "byTactic"]));

/// `expandMacrosInPatterns matchAlts` (`MacroM`): the alternatives' patterns macro-expanded (with
/// `expandMacros`' default filter, which stops at `by` blocks).
pub fn expand_macros_in_patterns(
    k: &LList<Name>,
    match_alts: LArray<MatchAltView>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    LArray<MatchAltView>,
> {
    use lean_types::init::prelude::{ResultApi, ResultView};
    let _ = k;
    let mut st = st;
    let mut out = Vec::with_capacity(match_alts.len());
    for alt in match_alts.iter() {
        let mut pats = Vec::with_capacity(alt.patterns().len());
        for p in alt.patterns().iter() {
            let filter = Closure::from_fn(1, |args| {
                let k = Name::from_obj(args.into_iter().next().expect("a node kind"));
                Obj::boxed(!name_beq(&k, BY_TACTIC.get()) as usize)
            });
            let r = lean_calls::init::meta::defs::expand_macros(
                p.clone(),
                filter.into_obj(),
                ctx.clone(),
                st,
            );
            match r.view() {
                ResultView::Ok { a0, a1 } => {
                    pats.push(a0.clone());
                    st = a1.clone();
                }
                ResultView::Error { a0, a1 } => {
                    return lean_types::init::prelude::Result::error(a0.clone(), a1.clone());
                }
                _ => unreachable!(),
            }
        }
        out.push(alt.clone().with_patterns(LArray::from_vec(pats)));
    }
    lean_types::init::prelude::Result::ok(LArray::from_vec(out), st)
}
