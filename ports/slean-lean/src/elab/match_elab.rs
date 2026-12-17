//! Port of Lean v4.36.0's `src/Lean/Elab/Match.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): `match` elaboration helpers on the safe API. The pattern elaboration, dependent
//! elimination and alternative elaboration stay compiled for now.

use crate::elab::options::name_of;
use crate::elab::term::term_elab_m as tem;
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
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

/// `mkUserNameFor e`: a fresh user name for a discriminant, after the variable's own name.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.mkUserNameFor", boxed)]
pub fn mk_user_name_for(m: &mut TermM<'_>, e: Expr) -> Result<Name> {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            let n = crate::meta::meta_basic::exports::fvar_id_get_user_name(
                m.inner_mut(),
                fvar_id.clone(),
            )?;
            crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), n)
        }
        _ => ::lean_obj::retype_result(crate::elab::app::mk_fresh_binder_name_core_spec(
            m.inner_mut().inner_mut(),
        )),
    }
}

/// `isAtomicDiscr discr`: an identifier, `@x` or `?x` (aborting on a missing discriminant).
#[lean_obj::lean_export("Lean.Elab.Term.isAtomicDiscr", boxed)]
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
    if slean_init::core_data::init::prelude::syntax_is_missing(&discr) {
        return Err(crate::elab::exception::abort_term_exception());
    }
    Ok(false)
}

/// `elabAtomicDiscr discr`: the term of a discriminant annotation.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabAtomicDiscr", boxed)]
pub fn elab_atomic_discr(m: &mut TermM<'_>, discr: &Syntax) -> Result<Expr> {
    tem::elab_term(m, arg(discr, 1), LOption::none(), true, true)
}

/// `mkFreshDiscrIdentFrom stx`: a fresh `h` identifier with `stx`'s source information.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.mkFreshDiscrIdentFrom",
    boxed
)]
pub fn mk_fresh_discr_ident_from(m: &mut CoreM<'_>, stx: &Syntax) -> Result<Syntax> {
    let n = crate::env::core_m_ops::mk_fresh_user_name(m, H.get().clone())?;
    Ok(
        slean_init::core_data::init::meta::defs::mk_ident_from(stx, n, false)
            .raw()
            .clone(),
    )
}

/// `elabInaccessible`: `.(e)`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.inaccessible",
    decl = "Lean.Elab.Term.elabInaccessible",
    lean_src = "Lean/Elab/Match.lean:157",
    range = "157:34-159:25",
    selection = "157:38-157:54"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabInaccessible", boxed)]
pub fn elab_inaccessible(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let e = tem::elab_term(m, arg(stx, 1), expected_type_q, true, true)?;
    Ok(crate::data::vocab::expr3::mk_inaccessible(e))
}

/// `withPatternElabConfig x`: `x` in pattern mode without error-to-`sorry`.
#[lean_obj::lean_export("Lean.Elab.Term.withPatternElabConfig", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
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
// All of it is ported (`precheckMatch` included).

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
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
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
    slean_init::core_data::init::prelude::syntax_get_args(stx)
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

fn trace_match<'a, M: crate::core::rt::trace::TraceM<'a>>(
    m: &mut M,
    msg: impl FnOnce() -> MessageData,
) -> Result<()> {
    crate::core::rt::trace::trace(m, ELAB_MATCH.get(), msg)
}

/// `throwError msg` at a monad at or above `MetaM`.
fn throw_error_m<'a, M: crate::core::rt::trace::TraceM<'a>, T>(
    m: &mut M,
    msg: MessageData,
) -> Result<T> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::exception::ExceptionApi;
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
    let p = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx, e);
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
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::MetaFamily>(0, |mm, _| {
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
        crate::meta::scoped::exports::full_approx_def_eq_imp(mm, k)
    })?;
    tem::with_meta_ctx(m, &ctx, x)
}

/// The Meta context, free variables and body a compiled telescope gives its continuation.
fn telescope_ctx(
    m: &mut MetaM<'_>,
    run: impl FnOnce(&mut MetaM<'_>, Obj) -> Result<Obj>,
) -> Result<(lean_types::lean::meta::basic::Context, LArray<Expr>, Expr)> {
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::MetaFamily>(2, |mm, args| {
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
    let fvar_id = crate::elab::binders::mk_fresh_fvar_id_typed(m)?;
    let ctx = m.inner().ctx().clone();
    let lctx = crate::data::vocab::local_context::mk_local_decl(
        ctx.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        lean_types::lean::expr::BinderInfo::from_repr(bi),
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
    );
    let fvar = crate::data::vocab::expr::mk_fvar(fvar_id);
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
    let c = crate::meta::basic_misc::exports::is_class_q(m.inner_mut(), fvar_type)?;
    let Some(c) = c.get().cloned() else {
        return k(m, fvar);
    };
    let fvar_id = crate::data::vocab::expr::fvar_id_bang(&fvar);
    let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id)?;
    if crate::data::vocab::local_context::is_implementation_detail(&decl) {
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
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let info = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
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
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, us } = f.view() else {
        return None;
    };
    let info = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Some((val.clone(), us.clone())),
        _ => None,
    }
}

fn app_args(e: &Expr) -> Vec<Expr> {
    crate::data::vocab::expr::get_app_args(e.clone())
        .iter()
        .cloned()
        .collect()
}

// ------------------------------------------------------------------- discriminants, match type

/// `elabMatchTypeAndDiscrs discrStxs matchOptMotive matchAltViews expectedType`: the
/// discriminants and the match type (the motive's, when the user gave one, else abstracted from
/// the expected type).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchTypeAndDiscrs",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchTypeAndDiscrs.elabDiscrsWithMatchType",
    boxed
)]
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
        match_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), match_type)?;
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
                trace_match(m, move || crate::m!("discr #", i, " ", discr2, " : ", d3))?;
                if has_loose_bvars(&b) {
                    is_dep = true;
                }
                match_type = slean_leanobj::instantiate::instantiate1(&b, &discr);
                discrs.push(Discr::mk(discr, LOption::none()));
            }
            _ => {
                let msg = crate::m!(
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchTypeAndDiscrs.markIsDep"
)]
pub fn mark_is_dep(r: ElabMatchTypeAndDiscrsResult) -> ElabMatchTypeAndDiscrsResult {
    r.with_is_dep(true)
}

/// `elabMatchTypeAndDiscrs.expandDiscrIdent stx`: a `_` annotation becomes a fresh `h`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchTypeAndDiscrs.expandDiscrIdent", boxed, red_arg(x0, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn expand_discr_ident(m: &mut MetaM<'_>, stx: Syntax) -> Result<Syntax> {
    if is_of_kind(&stx, TERM_HOLE.get()) {
        mk_fresh_discr_ident_from(m.inner_mut(), &stx)
    } else {
        Ok(stx)
    }
}

/// `elabMatchTypeAndDiscrs.elabDiscrs i discrs`: the discriminants from `i` on, the match type
/// abstracted over them from the expected type.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchTypeAndDiscrs.elabDiscrs",
    boxed
)]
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
    let match_type_body = crate::meta::kabstract::exports::kabstract(
        m.inner_mut(),
        result.match_type().clone(),
        discr.clone(),
        lean_types::init::meta_types::Occurrences::all(),
    )?;
    if has_loose_bvars(&match_type_body) {
        result = mark_is_dep(result);
    }
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), discr)?;
    let ty = instantiate_mvars_meta(m.inner_mut(), ty);
    let discr_type = transform_used_let_only(m, ty)?;
    let match_type = crate::data::vocab::expr::mk_forall(
        user_name,
        lean_types::lean::expr::BinderInfo::Default,
        discr_type,
        match_type_body,
    );
    Ok(result.with_match_type(match_type))
}

/// `transform (usedLetOnly := true) e` in `TermElabM` (default `pre` and `post`).
fn transform_used_let_only(m: &mut TermM<'_>, e: Expr) -> Result<Expr> {
    let mut pre = crate::meta::transform::meta_continue;
    let mut post = crate::meta::transform::meta_done;
    crate::meta::transform::transform(m.inner_mut(), &e, &mut pre, &mut post, true, false)
}

// --------------------------------------------------------------------------------- alternatives

/// `getMatchAlt k alt`: the view of a `| ps,* => rhs` alternative (one pattern group).
#[lean_obj::lean_export("Lean.Elab.Term.getMatchAlt", boxed, red_arg(x1))]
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
#[lean_obj::lean_export("Lean.Elab.Term.getMatchAlts", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Term.withPatternVars", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_pattern_vars(m: &mut TermM<'_>, p_vars: LArray<Syntax>, k: Obj) -> Result<Obj> {
    with_pattern_vars_loop(m, p_vars, k, Nat::from_u64(0), LArray::new(), LArray::new())
}

/// `withPatternVars.loop i decls userNames`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.withPatternVars.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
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
    let ty = crate::meta::meta_basic::exports::mk_fresh_type_mvar(
        m.inner_mut(),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let n = slean_init::core_data::init::prelude::syntax_get_id(&p);
    let kind = crate::core::rt::compat::local_decl_kind_of_binder_name(&n);
    with_local_decl_t(
        m,
        n,
        lean_types::lean::expr::BinderInfo::Default as u8,
        ty,
        kind,
        move |m, x| {
            let decls = decls.push(PatternVarDecl::mk(crate::data::vocab::expr::fvar_id_bang(
                &x,
            )));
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.findDiscrRefinementPath",
    boxed
)]
pub fn find_discr_refinement_path(
    m: &mut MetaM<'_>,
    pattern: Expr,
    expected: Expr,
) -> Result<LOption<LList<Nat>>> {
    let t = crate::meta::infer_type::exports::infer_type_imp(m, pattern)?;
    let t = instantiate_mvars_meta(m, t);
    go_type(m, t, expected)
}

/// `findDiscrRefinementPath.checkCompatibleApps t d`: both are applications of constants, with
/// as many arguments, whose heads are definitionally equal.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.findDiscrRefinementPath.checkCompatibleApps",
    boxed
)]
pub fn check_compatible_apps(m: &mut MetaM<'_>, t: &Expr, d: &Expr) -> Result<LOption<Obj>> {
    if !matches!(d.view(), ExprView::App { .. }) {
        return Ok(LOption::none());
    }
    if crate::data::vocab::expr::get_app_num_args(t)
        != crate::data::vocab::expr::get_app_num_args(d)
    {
        return Ok(LOption::none());
    }
    let t_fn = crate::data::vocab::expr::get_app_fn(t);
    let d_fn = crate::data::vocab::expr::get_app_fn(d);
    if !(matches!(t_fn.view(), ExprView::Const { .. })
        && matches!(d_fn.view(), ExprView::Const { .. }))
    {
        return Ok(LOption::none());
    }
    if !crate::meta::meta_basic::exports::is_expr_def_eq(m, t_fn, d_fn)? {
        return Ok(LOption::none());
    }
    Ok(LOption::some(Obj::boxed(0)))
}

fn nat_list_cons(i: usize, rest: LList<Nat>) -> LList<Nat> {
    LList::cons(Nat::from_u64(i as u64), rest)
}

/// `findDiscrRefinementPath.goType t d`: the visitor for inductive types.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.findDiscrRefinementPath.goType",
    boxed
)]
pub fn go_type(m: &mut MetaM<'_>, t: Expr, d: Expr) -> Result<LOption<LList<Nat>>> {
    let t = crate::meta::whnf::exports::whnf_imp(m, t)?;
    let d = crate::meta::whnf::exports::whnf_imp(m, d)?;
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
    let default = || crate::data::vocab::expr::mk_sort(lean_types::lean::level::Level::zero());
    for i in 0..num_params {
        let t_arg = t_args.get(i).cloned().unwrap_or_else(default);
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !crate::meta::meta_basic::exports::is_expr_def_eq(m, t_arg.clone(), d_arg.clone())? {
            return Ok(match go_type(m, t_arg, d_arg)?.get() {
                Some(p) => LOption::some(nat_list_cons(i, p.clone())),
                None => LOption::none(),
            });
        }
    }
    for i in num_params..t_args.len() {
        let t_arg = t_args[i].clone();
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !crate::meta::meta_basic::exports::is_expr_def_eq(m, t_arg.clone(), d_arg.clone())? {
            return Ok(match go_index(m, t_arg, d_arg)?.get() {
                Some(p) => LOption::some(nat_list_cons(i, p.clone())),
                None => LOption::none(),
            });
        }
    }
    Ok(LOption::none())
}

/// `findDiscrRefinementPath.goIndex t d`: the visitor for indexed families.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.findDiscrRefinementPath.goIndex",
    boxed
)]
pub fn go_index(m: &mut MetaM<'_>, t: Expr, d: Expr) -> Result<LOption<LList<Nat>>> {
    let t = crate::meta::meta_basic::exports::whnf_d(m, t)?;
    let d = crate::meta::meta_basic::exports::whnf_d(m, d)?;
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
    let default = || crate::data::vocab::expr::mk_sort(lean_types::lean::level::Level::zero());
    for i in 0..num_params {
        let t_arg = t_args.get(i).cloned().unwrap_or_else(default);
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !crate::meta::meta_basic::exports::is_expr_def_eq(m, t_arg, d_arg)? {
            return Ok(LOption::none());
        }
    }
    for i in num_params..t_args.len() {
        let t_arg = t_args.get(i).cloned().unwrap_or_else(default);
        let d_arg = d_args.get(i).cloned().unwrap_or_else(default);
        if !crate::meta::meta_basic::exports::is_expr_def_eq(m, t_arg.clone(), d_arg.clone())? {
            return Ok(match go_index(m, t_arg, d_arg)?.get() {
                Some(p) => LOption::some(nat_list_cons(i, p.clone())),
                None => LOption::none(),
            });
        }
    }
    Ok(LOption::none())
}

/// `eraseIndices type`: the type with its (nested) indices replaced by fresh metavariables.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.eraseIndices", boxed)]
pub fn erase_indices(m: &mut MetaM<'_>, ty: Expr) -> Result<Expr> {
    let ty2 = crate::meta::meta_basic::exports::whnf_d(m, ty.clone())?;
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
    let f = crate::data::vocab::expr::get_app_fn(&ty2);
    let result = crate::data::vocab::expr::mk_app_n(f, &LArray::from_vec(params));
    let result_type = crate::meta::infer_type::exports::infer_type_imp(m, result.clone())?;
    let n_indices = args.len().saturating_sub(num_params);
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
        m,
        result_type,
        LOption::some(Nat::from_u64(n_indices as u64)),
        lean_types::lean::metavar_context::MetavarKind::Natural,
    )?;
    let new_indices = r.fst().clone();
    Ok(crate::data::vocab::expr::mk_app_n(result, &new_indices))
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
        .map(|x| crate::data::vocab::message_format::of_expr_port(x.clone()))
        .collect();
    crate::data::vocab::message::message_of_list(LList::from_vec(ms))
}

fn expr_eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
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
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

fn mvar_id_cmp(
    a: &lean_types::lean::expr::MVarId,
    b: &lean_types::lean::expr::MVarId,
) -> core::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

fn fvar_id_eq(a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId) -> bool {
    name_beq(a.name(), b.name())
}

/// `ToDepElimPattern.throwInvalidPattern e`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.throwInvalidPattern", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn throw_invalid_pattern(m: &mut MetaM<'_>, e: Expr) -> Result<Obj> {
    let msg = mcat(
        mtext("Invalid pattern"),
        crate::data::vocab::message_format::indent_expr_port(e),
    );
    throw_error_m(m, msg)
}

/// `ToDepElimPattern.isExplicitPatternVar e`: `e` is a pattern variable the user wrote.
#[lean_obj::lean_export("Lean.Elab.Term.ToDepElimPattern.isExplicitPatternVar", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.withMVar", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
        crate::meta::meta_basic::exports::mvar_id_get_decl(m.inner_mut().inner_mut(), mvar_id)?;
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.applyRefMap",
    boxed
)]
pub fn apply_ref_map(e: &Expr, map: Obj) -> Expr {
    use slean_rt::containers::hash_map::HashMapExt;
    let map = lean_types::lean_std::data::hash_map::basic::HashMap::<Expr, Expr>::from_obj(map);
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
        let e = Expr::from_obj(args.into_iter().next().expect("a subterm"));
        if crate::data::vocab::expr3::pattern_with_ref_q(&e)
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
    crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
}

/// `ToDepElimPattern.whnfPreservingPatternRef e`: `whnf`, keeping the `patternWithRef`
/// annotations unless the result is a constructor application.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.whnfPreservingPatternRef",
    boxed
)]
pub fn whnf_preserving_pattern_ref(m: &mut MetaM<'_>, e: Expr) -> Result<Expr> {
    let e_new = crate::meta::whnf::exports::whnf_imp(m, e.clone())?;
    if crate::meta::dec_level::exports::is_constructor_app(m, e_new.clone())? {
        Ok(e_new)
    } else {
        let map = crate::elab::match_elab::mk_pattern_ref_map(e);
        Ok(apply_ref_map(&e_new, map))
    }
}

/// `ToDepElimPattern.normalize e`: the pattern normalized (inaccessible annotations where the
/// pattern cannot be matched on), its pattern variables collected.
#[lean_obj::lean_export("Lean.Elab.Term.ToDepElimPattern.normalize", boxed)]
pub fn normalize(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<Expr> {
    if let Some(e) = crate::data::vocab::expr3::inaccessible_q(&e).get().cloned() {
        return process_inaccessible(m, e);
    }
    if let Some(p) = crate::data::vocab::expr3::pattern_with_ref_q(&e)
        .get()
        .cloned()
    {
        let (r, e) = (p.fst().clone(), p.snd().clone());
        let e = normalize(m, e)?;
        return Ok(crate::data::vocab::expr3::mk_pattern_with_ref(e, r));
    }
    if let Some(p) = crate::data::util::recognizers::array_lit_q(&e)
        .get()
        .cloned()
    {
        let (alpha, lits) = (p.fst().clone(), p.snd().clone());
        let mut new_lits = Vec::new();
        for l in lits.iter() {
            new_lits.push(normalize(m, l.clone())?);
        }
        return crate::meta::app_builder::exports::mk_array_lit(
            m.inner_mut().inner_mut(),
            alpha,
            LList::from_vec(new_lits),
        );
    }
    if let Some(e) = crate::meta_match::match_::named_patterns::exports::is_named_pattern_q(&e)
        .get()
        .cloned()
    {
        let args = app_args(&e);
        let x = args[1].clone();
        let p = args[2].clone();
        let h = args[3].clone();
        if !(is_fvar(&crate::data::vocab::expr::consume_mdata(&x))
            && is_fvar(&crate::data::vocab::expr::consume_mdata(&h)))
        {
            return throw_error_m(
                m,
                mtext("Unexpected occurrence of auxiliary declaration 'namedPattern'"),
            );
        }
        add_var(m, x.clone())?;
        let p = normalize(m, p)?;
        add_var(m, h.clone())?;
        let f = crate::data::vocab::expr::get_app_fn(&e);
        let r = crate::data::vocab::expr::mk_app(
            crate::data::vocab::expr::mk_app(
                crate::data::vocab::expr::mk_app(
                    crate::data::vocab::expr::mk_app(f, args[0].clone()),
                    x,
                ),
                p,
            ),
            h,
        );
        return Ok(r);
    }
    if crate::meta_match::match_::value::exports::is_match_value(
        m.inner_mut().inner_mut(),
        e.clone(),
    )? {
        return Ok(e);
    }
    if is_fvar(&e) {
        if is_explicit_pattern_var(m, &e)? {
            return process_var(m, e);
        }
        return Ok(crate::data::vocab::expr3::mk_inaccessible(e));
    }
    let f = crate::data::vocab::expr::get_app_fn(&e);
    if is_mvar(&f) {
        let e_new = instantiate_mvars_meta(m.inner_mut().inner_mut(), e.clone());
        if !expr_eqv(&e_new, &e) {
            let mvar_id = crate::data::vocab::expr::mvar_id_bang(&f);
            return with_mvar_core(m, mvar_id, |m| normalize(m, e_new));
        } else if is_mvar(&e) {
            let mvar_id = crate::data::vocab::expr::mvar_id_bang(&e);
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
            let e = crate::meta::transform::exports::erase_inaccessible_annotations(
                m.inner_mut().inner_mut().inner_mut(),
                e,
            )?;
            Ok(crate::data::vocab::expr3::mk_inaccessible(e))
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
            Ok(crate::data::vocab::expr::mk_app_n(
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.normalize.addVar", boxed, red_arg(x0, x2 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn add_var(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<()> {
    let e = crate::meta::transform::exports::erase_pattern_ref_annotations(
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.normalize.processVar", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn process_var(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<Expr> {
    let e2 = crate::meta::transform::exports::erase_pattern_ref_annotations(
        m.inner_mut().inner_mut().inner_mut(),
        e.clone(),
    )?;
    let seen = m.with_state(|s| s.pattern_vars().iter().any(|x| expr_eqv(x, &e2)));
    if seen {
        let e = crate::meta::transform::exports::erase_inaccessible_annotations(
            m.inner_mut().inner_mut().inner_mut(),
            e,
        )?;
        return Ok(crate::data::vocab::expr3::mk_inaccessible(e));
    }
    if is_mvar(&e2) {
        let user_name = m.ctx().user_name().clone();
        crate::meta::tactic_util::exports::set_tag(
            m.inner_mut().inner_mut(),
            crate::data::vocab::expr::mvar_id_bang(&e2),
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.normalize.processInaccessible",
    boxed
)]
pub fn process_inaccessible(m: &mut ToDepElimPatternM<'_>, e: Expr) -> Result<Expr> {
    let e2 = crate::meta::transform::exports::erase_pattern_ref_annotations(
        m.inner_mut().inner_mut().inner_mut(),
        e.clone(),
    )?;
    if is_fvar(&e2) {
        if is_explicit_pattern_var(m, &e2)? {
            return process_var(m, e);
        }
        return Ok(crate::data::vocab::expr3::mk_inaccessible(e));
    }
    let f = crate::data::vocab::expr::get_app_fn(&e2);
    if is_mvar(&f) {
        let e_new = instantiate_mvars_meta(m.inner_mut().inner_mut(), e2.clone());
        if !expr_eqv(&e_new, &e2) {
            let mvar_id = crate::data::vocab::expr::mvar_id_bang(&f);
            with_mvar_core(m, mvar_id, |m| process_inaccessible(m, e_new))
        } else if is_mvar(&e2) {
            let mvar_id = crate::data::vocab::expr::mvar_id_bang(&e2);
            with_mvar_core(m, mvar_id, |m| process_var(m, e2))
        } else {
            let r = throw_invalid_pattern(m.inner_mut().inner_mut(), e)?;
            Ok(Expr::from_obj(r))
        }
    } else {
        let e = instantiate_mvars_meta(m.inner_mut().inner_mut(), e);
        let e = crate::meta::transform::exports::erase_inaccessible_annotations(
            m.inner_mut().inner_mut().inner_mut(),
            e,
        )?;
        Ok(crate::data::vocab::expr3::mk_inaccessible(e))
    }
}

/// `ToDepElimPattern.packMatchTypePatterns matchType ps`: `PProd.mk` nests of the match type
/// and the patterns.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.packMatchTypePatterns",
    boxed
)]
pub fn pack_match_type_patterns(
    m: &mut MetaM<'_>,
    match_type: Expr,
    ps: &LArray<Expr>,
) -> Result<Expr> {
    let mut result = match_type;
    for p in ps.iter() {
        result = crate::meta::app_builder::exports::mk_app_m(
            m,
            PPROD_MK.get().clone(),
            LArray::from_vec(vec![result, p.clone()]),
        )?;
    }
    Ok(result)
}

/// `ToDepElimPattern.unpackMatchTypePatterns p`: the inverse of `packMatchTypePatterns`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.unpackMatchTypePatterns"
)]
pub fn unpack_match_type_patterns(p: Expr) -> Prod<Expr, LArray<Expr>> {
    if crate::data::vocab::expr::is_app_of(&p, PPROD_MK.get()) {
        let args = app_args(&p);
        let r = unpack_match_type_patterns(args[2].clone());
        let (match_type, ps) = (r.fst().clone(), r.snd().clone());
        Prod::new(match_type, ps.push(args[3].clone()))
    } else {
        Prod::new(p, LArray::new())
    }
}

/// `ToDepElimPattern.toPattern e`: the `Pattern` a normalized pattern encodes.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.toPattern",
    boxed
)]
pub fn to_pattern(m: &mut MetaM<'_>, e: Expr) -> Result<Pattern> {
    if let Some(e) = crate::data::vocab::expr3::inaccessible_q(&e).get().cloned() {
        return Ok(Pattern::inaccessible(e));
    }
    if let Some(p) = crate::data::util::recognizers::array_lit_q(&e)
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
    if let Some(e) = crate::meta_match::match_::named_patterns::exports::is_named_pattern_q(&e)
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
    if crate::meta_match::match_::value::exports::is_match_value(m, e.clone())? {
        let v = crate::meta::lit_values::exports::norm_lit_value(m, e)?;
        return Ok(Pattern::val(v));
    }
    if let ExprView::Fvar { fvar_id } = e.view() {
        return Ok(Pattern::var(fvar_id.clone()));
    }
    let env = meta_env(m);
    match match_const_ctor(&env, &e) {
        None => {
            // `unreachable!` in `MetaM`: Lean's panic, whose result is `MetaM`'s default action.
            crate::meta::imports::panic_meta(
                m,
                "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.toPattern",
                "Lean.Elab.Match",
                622,
                44,
                "unreachable code has been reached",
            )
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
/// `<= v4.34` owned `pattern_vars` trampoline for `ToDepElimPattern.topSort` (spec 036 FR4).
#[allow(dead_code)]
pub fn top_sort_v434(m: &mut TermM<'_>, pattern_vars: LArray<Expr>) -> Result<LArray<Expr>> {
    top_sort(m, &pattern_vars)
}

#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.topSort",
    boxed
)]
pub fn top_sort(m: &mut TermM<'_>, pattern_vars: &LArray<Expr>) -> Result<LArray<Expr>> {
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use slean_rt::containers::TreeSetExt;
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.topSort.visit",
    boxed
)]
pub fn visit(m: &mut TopSortM<'_>, pattern_vars: &LArray<Expr>, e: Expr) -> Result<()> {
    use slean_rt::containers::TreeSetExt;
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
                    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(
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
                    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(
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
#[lean_obj::lean_export("Lean.Elab.Term.ToDepElimPattern.main", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
        let x = crate::data::vocab::expr::mk_fvar(explicit.clone());
        if !pattern_vars.iter().any(|p| expr_eqv(p, &x)) {
            let pats: Vec<MessageData> = ps
                .iter()
                .map(|p| crate::data::vocab::message_format::of_expr_port(p.clone()))
                .collect();
            let joined = crate::data::vocab::message::message_join_sep(
                LList::from_vec(pats),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "\n\n",
                )),
            );
            let msg = mcat(
                crate::m!(
                    "Invalid pattern(s): `",
                    x,
                    "` is an explicit pattern variable, but it only occurs in positions that are inaccessible to pattern matching:"
                ),
                crate::data::vocab::message::indent_d(joined),
            );
            return with_in_pattern(m, |m| throw_error_m(m, msg));
        }
    }
    let packed = crate::elab::match_elab::main_pack(m.inner_mut(), pattern_vars, ps, match_type)?;
    let packed2 = packed.clone();
    trace_match(m, move || crate::m!("packed: ", packed2))?;
    with_erased_fvars(m, explicit_pattern_vars, |m| {
        crate::meta::check::exports::check(
            m.inner_mut(),
            packed.clone(),
            lean_types::init::meta_types::TransparencyMode::All,
        )?;
        unpack_core(
            m,
            packed,
            LArray::new(),
            &mut |m, pattern_vars, patterns, match_type| {
                let mut local_decls = Vec::with_capacity(pattern_vars.len());
                for x in pattern_vars.iter() {
                    local_decls.push(crate::meta::meta_basic::exports::fvar_id_get_decl(
                        m.inner_mut(),
                        crate::data::vocab::expr::fvar_id_bang(x),
                    )?);
                }
                let (pv2, mt2) = (pattern_vars.clone(), match_type.clone());
                trace_match(m, move || {
                    mcat(
                        mcat(mtext("patternVars: "), msg_of_exprs(&pv2)),
                        crate::m!(", matchType: ", mt2),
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
    use crate::core::rt::CoreOps;
    use crate::core::rt::imports as core_lean;
    static IN_PATTERN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["_inPattern"]));
    let core = m.inner().inner();
    let options = core.options().clone();
    let options = if core.ctx().is_recording_deps() {
        crate::env::globals::core_report_violation(options)
    } else {
        crate::data::data::options::set_bool(options, IN_PATTERN.get().clone(), true)
    };
    let flags = core_lean::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if core_lean::kernel_is_diagnostics_enabled(&m.inner().inner().env()) != diag {
        m.inner_mut()
            .inner_mut()
            .modify_env(|env| core_lean::kernel_enable_diag(env, diag));
    }
    let (name, default) = core_lean::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &name, default);
    let ctx = m.inner().inner().ctx().clone();
    let cold = crate::core::rt::core_m::copy_of(ctx.to_cold())
        .with_options(options)
        .with_max_rec_depth(Nat::small(max_rec_depth));
    let cctx = lean_types::compat::core_ctx_with_option_flags(ctx.with_to_cold(cold), flags);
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
        lctx = crate::data::vocab::local_context::erase(lctx, id);
    }
    let insts: Vec<_> = ctx
        .local_instances()
        .iter()
        .filter(|li| {
            let x = crate::data::vocab::expr::fvar_id_bang(li.fvar());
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.main.unpack", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn unpack(m: &mut TermM<'_>, packed: Expr, k: Obj) -> Result<Obj> {
    unpack_go(m, k, packed, LArray::new())
}

/// `main.unpack.go packed patternVars`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.main.unpack.go", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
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
            let d = crate::meta::transform::exports::erase_inaccessible_annotations(
                m.inner_mut().inner_mut(),
                d,
            )?;
            let d = crate::meta::transform::exports::erase_pattern_ref_annotations(
                m.inner_mut().inner_mut(),
                d,
            )?;
            let kind = crate::core::rt::compat::local_decl_kind_of_binder_name(&n);
            with_local_decl_t(
                m,
                n,
                lean_types::lean::expr::BinderInfo::Default as u8,
                d,
                kind,
                move |m, pattern_var| {
                    let b = slean_leanobj::instantiate::instantiate1(&b, &pattern_var);
                    unpack_core(m, b, pattern_vars.push(pattern_var), k)
                },
            )
        }
        _ => {
            let r = unpack_match_type_patterns(packed);
            let (match_type, patterns) = (r.fst().clone(), r.snd().clone());
            let match_type = crate::meta::transform::exports::erase_inaccessible_annotations(
                m.inner_mut().inner_mut(),
                match_type,
            )?;
            let match_type = crate::meta::transform::exports::erase_pattern_ref_annotations(
                m.inner_mut().inner_mut(),
                match_type,
            )?;
            let mut ps = Vec::with_capacity(patterns.len());
            for p in patterns.iter() {
                ps.push(crate::elab::match_elab::save_pattern_info(m, p.clone())?);
            }
            k(m, pattern_vars, LArray::from_vec(ps), match_type)
        }
    }
}

/// `withDepElimPatterns patternVarDecls ps matchType k`.
#[lean_obj::lean_export("Lean.Elab.Term.withDepElimPatterns", erased = [0], boxed)]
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.withToClear", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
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
    let to_clear = crate::meta::basic_misc::exports::sort_fvar_ids(m.inner_mut(), to_clear)?;
    let tc2 = to_clear.clone();
    trace_match(m, move || {
        let xs: Vec<Expr> = tc2
            .iter()
            .map(|x| crate::data::vocab::expr::mk_fvar(x.clone()))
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
        if !expr_depends_on_t(m, ty.clone(), fvar_id.clone())? {
            // `lctx.anyM fun localDecl => pure (localDecl.fvarId != fvarId) <&&> localDeclDependsOn ..`
            let mut any = false;
            for decl in lctx_decls(&lctx) {
                let id = crate::data::vocab::local_context::fvar_id(&decl);
                if !fvar_id_eq(&id, fvar_id)
                    && local_decl_depends_on_t(m, decl.clone(), fvar_id.clone(), true)?
                {
                    any = true;
                    break;
                }
            }
            if !any {
                lctx = crate::data::vocab::local_context::erase(lctx, fvar_id);
                let kept: Vec<_> = local_insts
                    .iter()
                    .filter(|li| {
                        let x = crate::data::vocab::expr::fvar_id_bang(li.fvar());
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
    let decls = crate::data::data::persistent_array::to_array(lctx.decls());
    decls.iter().filter_map(|d| d.get().cloned()).collect()
}

/// `withEqs discrs patterns k`: `k` with an equation `h : discr = pattern` per discriminant
/// annotated with `h :`.
#[lean_obj::lean_export("Lean.Elab.Term.withEqs", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn with_eqs(
    m: &mut TermM<'_>,
    discrs: LArray<Discr>,
    patterns: LList<Pattern>,
    k: Obj,
) -> Result<Obj> {
    with_eqs_go(m, discrs, k, Nat::from_u64(0), patterns, LArray::new())
}

/// `withEqs.go i ps eqs`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.withEqs.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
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
        let p_expr =
            crate::meta_match::match_::basic::exports::pattern_to_expr(m.inner_mut(), p, false)?;
        let ty = crate::meta::app_builder::exports::mk_eq_heq(
            m.inner_mut(),
            discr.expr().clone(),
            p_expr,
        )?;
        let n = slean_init::core_data::init::prelude::syntax_get_id(&h);
        with_local_decl_t(
            m,
            n,
            lean_types::lean::expr::BinderInfo::Default as u8,
            ty,
            lean_types::lean::local_context::LocalDeclKind::Default as u8,
            move |m, eq| {
                crate::elab::term::term_elab_m::add_term_info_prime(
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.getIndexToInclude?", boxed, red_arg(x0, x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn get_index_to_include_q(
    m: &mut TermM<'_>,
    discr: Expr,
    path_to_index: &LList<Nat>,
) -> Result<LOption<Expr>> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), discr)?;
    get_index_to_include_go(m.inner_mut(), ty, path_to_index)
}

/// `getIndexToInclude?.go e path`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.getIndexToInclude?.go",
    boxed
)]
pub fn get_index_to_include_go(
    m: &mut MetaM<'_>,
    e: Expr,
    path: &LList<Nat>,
) -> Result<LOption<Expr>> {
    use lean_types::containers::ListView;
    match path.view() {
        ListView::Nil => Ok(LOption::some(e)),
        ListView::Cons { head, tail } => {
            let e = crate::meta::meta_basic::exports::whnf_d(m, e)?;
            let i = nat_usize_m(head);
            let n = nat_usize_m(&crate::data::vocab::expr::get_app_num_args(&e));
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.generalize", boxed)]
pub fn generalize(
    m: &mut TermM<'_>,
    discrs: LArray<Discr>,
    match_type: Expr,
    alt_views: LArray<MatchAltView>,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
) -> Result<GeneralizeResult> {
    use lean_types::BoxedApi;
    use slean_rt::containers::TreeSetExt;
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
    let ys_fvar_ids = crate::meta::generalize_vars::exports::get_fvars_to_generalize(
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
            .map(|y| crate::data::vocab::expr::mk_fvar(y.clone()))
            .collect(),
    );
    let (ctx, ds, ty) = telescope_ctx(m.inner_mut(), |mm, k| {
        crate::meta::scoped::exports::forall_bounded_telescope_imp(
            mm,
            match_type.clone(),
            LOption::some(Nat::from_u64(discrs.len() as u64)),
            k,
            false,
            false,
        )
    })?;
    let match_type2 = m.inner_mut().with_ctx(&ctx, |mm| -> Result<Expr> {
        let ty = crate::meta::binding::exports::mk_forall_fvars(
            mm,
            &ys,
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )?;
        let (mut discrs2, mut ds2) = (Vec::new(), Vec::new());
        for (di, d) in discr_exprs.iter().zip(ds.iter()) {
            if is_fvar(di) {
                discrs2.push(di.clone());
                ds2.push(d.clone());
            }
        }
        let ty = crate::data::vocab::expr2::replace_fvars(
            &ty,
            &LArray::from_vec(discrs2),
            &LArray::from_vec(ds2),
        );
        crate::meta::binding::exports::mk_forall_fvars(
            mm,
            &ds,
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    })?;
    if !crate::meta::check::exports::is_type_correct(m.inner_mut(), match_type2.clone())? {
        return Ok(unchanged(discrs, match_type, alt_views));
    }
    let mut new_discrs: Vec<Discr> = discrs.iter().cloned().collect();
    new_discrs.extend(ys.iter().map(|y| Discr::mk(y.clone(), LOption::none())));
    let mut new_alt_views = Vec::with_capacity(alt_views.len());
    for alt_view in alt_views.iter() {
        let pattern_vars =
            crate::elab_decl::pattern_var::get_patterns_vars(m, alt_view.patterns())?;
        // `ys.foldrM (init := #[])`: from the last variable to the first.
        let mut ys_user_names: Vec<Name> = Vec::new();
        for y in ys.iter().collect::<Vec<_>>().into_iter().rev() {
            let y_decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
                m.inner_mut(),
                crate::data::vocab::expr::fvar_id_bang(y),
            )?;
            let mut y_user_name = crate::data::vocab::local_context::user_name(&y_decl);
            if ys_user_names.iter().any(|n| name_beq(n, &y_user_name)) {
                y_user_name = crate::env::core_m_ops::mk_fresh_user_name(
                    m.inner_mut().inner_mut(),
                    y_user_name,
                )?;
            } else if pattern_vars.iter().any(|x| {
                name_beq(
                    &slean_init::core_data::init::prelude::syntax_get_id(x),
                    &y_user_name,
                )
            }) {
                y_user_name = crate::env::core_m_ops::mk_fresh_user_name(
                    m.inner_mut().inner_mut(),
                    y_user_name,
                )?;
            }
            ys_user_names.push(y_user_name);
        }
        let r = {
            use crate::core::rt::CoreOps;
            m.inner().inner().ref_()
        };
        let ys_ids: Vec<Syntax> = ys_user_names
            .into_iter()
            .rev()
            .map(|n| {
                slean_init::core_data::init::meta::defs::mk_ident_from(&r, n, false)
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltViews", boxed)]
pub fn elab_match_alt_views(
    m: &mut TermM<'_>,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
    discrs: LArray<Discr>,
    match_type: Expr,
    alt_views: LArray<MatchAltView>,
) -> Result<AltsResult> {
    elab_match_alt_views_loop(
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltViews.throwEx", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn throw_ex(m: &mut TermM<'_>, p: SavedFirst) -> Result<Obj> {
    crate::elab::term::term_elab_m::saved_state_restore(m, p.fst().clone(), true)?;
    Err(p.snd().clone())
}

/// `elabMatchAltViews.updateFirst first? ex`: the first error with the state it was raised in.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltViews.updateFirst", boxed, red_arg(x0, x1, x3 borrowed, x5 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn update_first(
    m: &mut TermM<'_>,
    first_q: LOption<SavedFirst>,
    ex: Exception,
) -> Result<SavedFirst> {
    match first_q.get() {
        None => {
            let s = crate::elab::term::term_elab_m::save_state(m)?;
            Ok(Prod::new(s, ex))
        }
        Some(first) => Ok(first.clone()),
    }
}

/// `elabMatchAltViews.containsFVar es fvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltViews.containsFVar",
    boxed
)]
pub fn contains_fvar(es: &LArray<Expr>, fvar_id: &lean_types::lean::expr::FVarId) -> bool {
    es.iter().any(|e| match e.view() {
        ExprView::Fvar { fvar_id: x } => fvar_id_eq(x, fvar_id),
        _ => false,
    })
}

/// `elabMatchAltViews.collectDeps indices discrs`: the indices, with the variables the
/// discriminants' types depend on that depend on them.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltViews.collectDeps",
    boxed
)]
pub fn collect_deps(
    m: &mut TermM<'_>,
    indices: &LArray<Expr>,
    discrs: &LArray<Expr>,
) -> Result<LArray<Expr>> {
    use lean_types::lean::util::collect_f_vars::{State as CollectState, StateApi as _};
    use slean_rt::containers::TreeSetExt;
    let mut s: CollectState = crate::meta::imports::collect_fvars_state_default();
    for discr in discrs.iter() {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), discr.clone())?;
        let ty = instantiate_mvars_meta(m.inner_mut(), ty);
        s = crate::data::util::collect_fvars::collect_fvars(s, ty);
    }
    let (indices_fvar, indices_non_fvar): (Vec<Expr>, Vec<Expr>) =
        indices.iter().cloned().partition(is_fvar);
    let indices_fvar: Vec<lean_types::lean::expr::FVarId> = indices_fvar
        .iter()
        .map(crate::data::vocab::expr::fvar_id_bang)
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
                crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id.clone())?;
            for index_fvar_id in indices_fvar.iter() {
                if local_decl_depends_on_t(m, local_decl.clone(), index_fvar_id.clone(), true)? {
                    to_add.push(fvar_id.clone());
                }
            }
        }
    }
    let mut all = indices_fvar;
    all.extend(to_add);
    let indices_fvar =
        crate::meta::basic_misc::exports::sort_fvar_ids(m.inner_mut(), LArray::from_vec(all))?;
    let mut out: Vec<Expr> = indices_fvar
        .iter()
        .map(|x| crate::data::vocab::expr::mk_fvar(x.clone()))
        .collect();
    out.extend(indices_non_fvar);
    Ok(LArray::from_vec(out))
}

/// `elabMatchAltViews.updateMatchType indices matchType`: the match type abstracted over the new
/// discriminants (type checked).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltViews.updateMatchType",
    boxed
)]
pub fn update_match_type(
    m: &mut TermM<'_>,
    indices: &LArray<Expr>,
    match_type: Expr,
) -> Result<Expr> {
    let mut match_type = match_type;
    for index in indices.iter().collect::<Vec<_>>().into_iter().rev() {
        let index_type =
            crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), index.clone())?;
        let match_type_body = crate::meta::kabstract::exports::kabstract(
            m.inner_mut(),
            match_type,
            index.clone(),
            lean_types::init::meta_types::Occurrences::all(),
        )?;
        let user_name = mk_user_name_for(m, index.clone())?;
        match_type = crate::data::vocab::expr::mk_forall(
            user_name,
            lean_types::lean::expr::BinderInfo::Default,
            index_type,
            match_type_body,
        );
    }
    crate::meta::check::exports::check(
        m.inner_mut(),
        match_type.clone(),
        lean_types::init::meta_types::TransparencyMode::All,
    )?;
    Ok(match_type)
}

/// `mkMatcher input`.
#[lean_obj::lean_export("Lean.Elab.Term.mkMatcher", boxed)]
pub fn mk_matcher(
    m: &mut TermM<'_>,
    input: lean_types::lean::meta::r#match::r#match::MkMatcherInput,
) -> Result<lean_types::lean::meta::r#match::basic::MatcherResult> {
    crate::meta_match::match_::match_::exports::mk_matcher(m.inner_mut(), input)
}

/// `mkRedundantAlternativeMsg altName? altMsg?`.
#[lean_obj::lean_export("Lean.Elab.Term.mkRedundantAlternativeMsg")]
pub fn mk_redundant_alternative_msg(
    alt_name_q: LOption<Name>,
    alt_msg_q: LOption<MessageData>,
) -> MessageData {
    let alt_name = match alt_name_q.get() {
        Some(n) => mcat(
            mcat(
                mtext(" '"),
                crate::data::vocab::message::message_of_name(n.clone()),
            ),
            mtext("'"),
        ),
        None => mtext(""),
    };
    let alt_msg = match alt_msg_q.get() {
        Some(msg) => mcat(
            crate::data::vocab::message::indent_d(msg.clone()),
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
#[lean_obj::lean_export("Lean.Elab.Term.instantiateAltLHSs", boxed)]
pub fn instantiate_alt_lhss(m: &mut TermM<'_>, lhss: LArray<AltLHS>) -> Result<LList<AltLHS>> {
    let mut out = Vec::with_capacity(lhss.len());
    for alt_lhs in lhss.iter() {
        let alt_lhs = crate::meta_match::match_::basic::exports::instantiate_alt_lhs_mvars(
            m.inner_mut(),
            alt_lhs.clone(),
        )?;
        let r = alt_lhs.r#ref().clone();
        let a2 = alt_lhs.clone();
        tem::with_ref(m, &r, move |m| -> Result<()> {
            use lean_types::expr_data::ExprDataApi;
            let decls: Vec<_> = a2.fvar_decls().iter().cloned().collect();
            for d in decls.iter() {
                if crate::data::vocab::local_context::has_expr_mvar(d) {
                    tem::try_postpone(m)?;
                    let d = d.clone();
                    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                        lean_types::monad::TermFamily,
                    >(0, move |m, _| {
                        let ty = crate::data::vocab::local_context::ty(&d);
                        crate::elab::synthetic_m_vars::run_pending_tactics_at(m, ty.clone())
                            .map_err(|e| e.into_obj())?;
                        let ty2 = instantiate_mvars_meta(m.inner_mut(), ty.clone());
                        if ty2.has_expr_mvar() {
                            let msg = mcat(
                                crate::m!(
                                    "Invalid match expression: The type of pattern variable '",
                                    crate::data::vocab::local_context::to_expr(d.clone()),
                                    "' contains metavariables:"
                                ),
                                crate::data::vocab::message_format::indent_expr_port(ty),
                            );
                            return tem::throw_mvar_error(m, msg).map_err(|e| e.into_obj());
                        }
                        Ok(Obj::boxed(0))
                    });
                    with_existing_local_decls_t(m, a2.fvar_decls().clone(), k.into_obj())?;
                }
            }
            for p in a2.patterns().iter() {
                let pi = crate::meta_match::match_::basic::exports::instantiate_pattern_mvars(
                    m.inner_mut(),
                    p.clone(),
                )?;
                if crate::meta_match::match_::basic::exports::pattern_has_expr_mvar(&pi) {
                    tem::try_postpone(m)?;
                    let p = p.clone();
                    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                        lean_types::monad::TermFamily,
                    >(0, move |m, _| {
                        let e = crate::meta_match::match_::basic::exports::pattern_to_expr(
                            m.inner_mut(),
                            p.clone(),
                            false,
                        )
                        .map_err(|e| e.into_obj())?;
                        let msg = mcat(
                            mtext("Invalid match expression: This pattern contains metavariables:"),
                            crate::data::vocab::message_format::indent_expr_port(e),
                        );
                        tem::throw_mvar_error(m, msg).map_err(|e| e.into_obj())
                    });
                    with_existing_local_decls_t(m, a2.fvar_decls().clone(), k.into_obj())?;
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAux", boxed)]
pub fn elab_match_aux(
    m: &mut TermM<'_>,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
    discr_stxs: LArray<Syntax>,
    alt_views: LArray<MatchAltView>,
    match_opt_motive: Syntax,
    expected_type: Expr,
) -> Result<Expr> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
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
        let (body, _scope_body) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::TermFamily,
        >(0, move |m, _| {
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
            crate::elab::match_elab::is_match_unit_q(m.inner_mut(), &alt_lhss, &rhss)?
        };
        if let Some(r) = unit_r.get() {
            return Ok(r.clone());
        }
        let num_discrs = discrs.len();
        let matcher_name =
            crate::elab::term::term_elab_m::mk_aux_name(m, MATCH_NAME.get().clone())?;
        use lean_types::lean::meta::r#match::r#match::{MkMatcherInput, MkMatcherInputApi};
        use lean_types::lean::meta::r#match::matcher_info::{DiscrInfo, DiscrInfoApi};
        let discr_infos: Vec<DiscrInfo> = discrs
            .iter()
            .map(|d| {
                let h_name = match d.h_q().get() {
                    Some(h) => {
                        LOption::some(slean_init::core_data::init::prelude::syntax_get_id(h))
                    }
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
        crate::elab::match_elab::report_matcher_result_errors(
            m,
            &alt_lhss,
            matcher_result.clone(),
        )?;
        Closure::from_obj(matcher_result.add_matcher().clone())
            .call(m.inner_mut(), Vec::new())
            .map_err(Exception::from_obj)?;
        let (ctx, xs, body) = telescope_ctx(m.inner_mut(), |mm, k| {
            crate::meta::scoped::exports::forall_bounded_telescope_imp(
                mm,
                match_type.clone(),
                LOption::some(Nat::from_u64(num_discrs as u64)),
                k,
                false,
                false,
            )
        })?;
        let motive = m.inner_mut().with_ctx(&ctx, |mm| {
            crate::meta::binding::exports::mk_lambda_fvars(
                mm,
                &xs,
                body,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        })?;
        let r = crate::data::vocab::expr::mk_app(matcher_result.matcher().clone(), motive);
        let discr_exprs: Vec<Expr> = discrs.iter().map(|d| d.expr().clone()).collect();
        let r = crate::data::vocab::expr::mk_app_n(r, &LArray::from_vec(discr_exprs));
        let r = crate::data::vocab::expr::mk_app_n(r, &rhss);
        let r2 = r.clone();
        trace_match(m, move || crate::m!("result: ", r2))?;
        Ok(r)
    }
}

// Up to v4.36 (`elabMatchAux`, its caller, is held on v4.37).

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
    let (action, _scope_action) = crate::elab::scoped::scoped_fn(2, move |args| {
        let mut it = args.into_iter();
        let ctx = lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
        let st = lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
        crate::elab::match_elab::expand_macros_in_patterns(&k, alt_views.clone(), &ctx, st)
            .into_obj()
    });
    let match_alts =
        LArray::<MatchAltView>::from_obj(crate::elab::util::lift_macro_m(m, &action.into_obj())?);
    let mt2 = match_type.clone();
    trace_match(m, move || crate::m!("matchType: ", mt2))?;
    let r = elab_match_alt_views(m, generalizing_q, discrs, match_type, match_alts)?;
    let discrs = r.fst().clone();
    let match_type = r.snd().fst().clone();
    let alts = r.snd().snd().fst().clone();
    let refined = r.snd().snd().snd().get();
    let is_dep = is_dep || refined;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(m)?;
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
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.getDiscrs", boxed)]
pub fn get_discrs(match_stx: &Syntax) -> LArray<Syntax> {
    sep_elems(&get_args(&arg(match_stx, 3)))
}

/// `getMatchOptMotive matchStx`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.getMatchOptMotive", boxed)]
pub fn get_match_opt_motive(match_stx: &Syntax) -> Syntax {
    arg(match_stx, 2)
}

/// `waitExpectedType expectedType?`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.waitExpectedType", boxed)]
pub fn wait_expected_type(m: &mut TermM<'_>, expected_type_q: LOption<Expr>) -> Result<Expr> {
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    match expected_type_q.get() {
        Some(e) => Ok(e.clone()),
        None => crate::meta::meta_basic::exports::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            Name::anonymous(),
        ),
    }
}

/// `tryPostponeIfDiscrTypeIsMVar matchStx`: postpones when a discriminant's type is not known yet
/// (when the user gave no motive).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.tryPostponeIfDiscrTypeIsMVar",
    boxed
)]
pub fn try_postpone_if_discr_type_is_mvar(m: &mut TermM<'_>, match_stx: &Syntax) -> Result<()> {
    if is_none_stx(&get_match_opt_motive(match_stx)) {
        let discrs = get_discrs(match_stx);
        for discr in discrs.iter() {
            let term = arg(discr, 1);
            let d = tem::elab_term(m, term, LOption::none(), true, true)?;
            let d_type =
                crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), d.clone())?;
            let dt2 = d_type.clone();
            if crate::core::rt::trace::is_tracing_enabled_for(
                crate::core::rt::trace::TraceM::trace_core(m),
                ELAB_MATCH.get(),
            ) {
                let dt = instantiate_mvars_meta(m.inner_mut(), dt2);
                let msg = crate::m!("discr ", d, " : ", dt);
                crate::core::rt::trace::add_trace(m, ELAB_MATCH.get(), msg)?;
            }
            tem::try_postpone_if_mvar(m, d_type)?;
        }
    }
    Ok(())
}

/// `waitExpectedTypeAndDiscrs matchStx expectedType?`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.waitExpectedTypeAndDiscrs",
    boxed
)]
pub fn wait_expected_type_and_discrs(
    m: &mut TermM<'_>,
    match_stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    try_postpone_if_discr_type_is_mvar(m, match_stx)?;
    match expected_type_q.get() {
        Some(e) => Ok(e.clone()),
        None => crate::meta::meta_basic::exports::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            Name::anonymous(),
        ),
    }
}

/// `elabMatchCore stx expectedType?`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchCore", boxed)]
pub fn elab_match_core(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let expected_type = wait_expected_type_and_discrs(m, &stx, expected_type_q)?;
    let discr_stxs = get_discrs(&stx);
    let gen_q = crate::elab::match_elab::get_match_generalizing_q(stx.clone());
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
#[lean_obj::lean_export("Lean.Elab.Term.isPatternVar", boxed)]
pub fn is_pattern_var(m: &mut TermM<'_>, stx: Syntax) -> Result<bool> {
    // Held on v4.37 (it resolves the identifier under `withoutCheckDeprecated` there): Rust callers
    // reach the compiled original.
    {
        use lean_types::lean::declaration::ConstantInfoView;
        match tem::resolve_id_q(m, stx.clone(), LString::new("pattern"), false)?.get() {
            None => Ok(is_atomic_ident(&stx)),
            Some(f) => match f.view() {
                ExprView::Const { decl_name, .. } => {
                    let env = env_of(m);
                    let info =
                        crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
                    match info.get().map(|i| i.view()) {
                    Some(ConstantInfoView::CtorInfo { .. }) => Ok(false),
                    Some(_) => Ok(!crate::meta_match::match_::match_pattern_attr::exports::has_match_pattern_attribute(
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
}

/// `isPatternVar.isAtomicIdent stx`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.isPatternVar.isAtomicIdent",
    boxed
)]
pub fn is_atomic_ident(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Ident { val, .. } => crate::data::data::name::is_atomic(
            &slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
        ),
        _ => false,
    }
}

static TERM_MATCH_DISCR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));

/// `elabMatch`: `match x with | y => rhs` with a pattern variable `y` is a `let`; the rest is
/// `elabMatchDefault`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.match",
    decl = "Lean.Elab.Term.elabMatch",
    lean_src = "Lean/Elab/Match.lean:1219",
    range = "1219:29-1236:37",
    selection = "1219:33-1219:42"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabMatch", boxed)]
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
            return crate::elab::match_elab::expand_simple_match(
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatch.elabMatchDefault",
    boxed
)]
pub fn elab_match_default(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let s2 = stx.clone();
    let (action, _scope_action) = crate::elab::scoped::scoped_fn(2, move |args| {
        let mut it = args.into_iter();
        let ctx = lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
        let st = lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
        crate::elab::binders_util::expand_match_alts_q(s2.clone(), &ctx, st).into_obj()
    });
    let r = LOption::<Syntax>::from_obj(crate::elab::util::lift_macro_m(m, &action.into_obj())?);
    if let Some(stx_new) = r.get().cloned() {
        return with_macro_expansion_t(m, stx.clone(), stx_new.clone(), |m| {
            tem::elab_term(m, stx_new, expected_type_q, true, true)
        });
    }
    if let Some(stx_new) = crate::elab::match_elab::expand_non_atomic_discrs_q(m, stx.clone())?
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
pub(crate) fn with_macro_expansion_t<T>(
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
    crate::elab::info_tree::main::with_info_context(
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
#[lean_obj::lean_export("Lean.Elab.Term.expandMacrosInPatterns", boxed)]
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
    // version-diff 4.36..4.37 (V4_37): held there, reached only below elab_match_aux and its v4.37
    // forward to the compiled original.
    use lean_types::init::prelude::{ResultApi, ResultView};
    let _ = k;
    let mut st = st;
    let mut out = Vec::with_capacity(match_alts.len());
    for alt in match_alts.iter() {
        let mut pats = Vec::with_capacity(alt.patterns().len());
        for p in alt.patterns().iter() {
            let (filter, _scope_filter) = crate::elab::scoped::scoped_fn(1, |args| {
                let k = Name::from_obj(args.into_iter().next().expect("a node kind"));
                Obj::boxed(!name_beq(&k, BY_TACTIC.get()) as usize)
            });
            let r = slean_init::core_data::init::meta::defs::expand_macros(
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

// ------------------------------------------------------------------ patterns and alternatives

type PatternResult = lean_types::init::prelude::Except<
    lean_types::lean::elab::r#match::PatternElabException,
    Prod<LArray<Expr>, Expr>,
>;

/// `elabPatterns patternStxs numDiscrs matchType`: the patterns elaborated against the match
/// type's domains (a type mismatch that refining a discriminant could fix is reported as a
/// `PatternElabException`).
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabPatterns", boxed)]
pub fn elab_patterns(
    m: &mut TermM<'_>,
    pattern_stxs: LArray<Syntax>,
    num_discrs: Nat,
    match_type: Expr,
) -> Result<PatternResult> {
    use lean_types::init::prelude::ExceptApi;
    use lean_types::lean::elab::r#match::{PatternElabException, PatternElabExceptionApi};
    let ctx = m.ctx().clone().with_implicit_lambda(false);
    m.with_ctx(&ctx, |m| {
        let mut patterns: Vec<Expr> = Vec::new();
        let mut match_type = match_type;
        let pattern_stxs =
            crate::elab::match_elab::check_num_patterns(m, num_discrs, pattern_stxs)?;
        for (idx, pattern_stx) in pattern_stxs.iter().enumerate() {
            match_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), match_type)?;
            let ExprView::ForallE {
                binder_type, body, ..
            } = match_type.view()
            else {
                let msg = crate::m!(
                    "Failed to elaborate match expression: Inferred ",
                    idx,
                    " discriminants, but more were found"
                );
                return throw_error_m(m, msg);
            };
            let (d, b) = (binder_type.clone(), body.clone());
            let s = crate::elab::term::term_elab_m::save_state(m)?;
            let (ps, d2) = (pattern_stx.clone(), d.clone());
            let attempt = tem::try_catch(
                m,
                |m| {
                    let (x, _scope_x) = crate::elab::scoped::scoped_monadic_fn::<
                        lean_types::monad::TermFamily,
                    >(0, move |m, _| {
                        let (ps, d2) = (ps.clone(), d2.clone());
                        let (inner, _scope_inner) = crate::elab::scoped::scoped_monadic_fn::<
                            lean_types::monad::TermFamily,
                        >(0, move |m, _| {
                            tem::elab_term_ensuring_type(
                                m,
                                ps.clone(),
                                LOption::some(d2.clone()),
                                true,
                                true,
                                LOption::none(),
                            )
                            .map(|e| e.into_obj())
                            .map_err(|e| e.into_obj())
                        });
                        with_pattern_elab_config(m, inner.into_obj()).map_err(|e| e.into_obj())
                    });
                    let r = crate::elab::synthetic_m_vars::with_synthesize_imp(
                        m,
                        x.into_obj(),
                        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
                    )?;
                    Ok(Ok(Expr::from_obj(r)))
                },
                |_, ex| Ok(Err(ex)),
            )?;
            let pattern = match attempt {
                Ok(p) => p,
                Err(ex) => {
                    crate::elab::term::term_elab_m::saved_state_restore(m, s.clone(), true)?;
                    let (ps, d3) = (pattern_stx.clone(), d.clone());
                    let (x, _scope_x) = crate::elab::scoped::scoped_monadic_fn::<
                        lean_types::monad::TermFamily,
                    >(0, move |m, _| {
                        let (ps, d3) = (ps.clone(), d3.clone());
                        let (inner, _scope_inner) = crate::elab::scoped::scoped_monadic_fn::<
                            lean_types::monad::TermFamily,
                        >(0, move |m, _| {
                            // `elabTermAndSynthesize patternStx (← eraseIndices d)`, inside
                            // `commitIfNoErrors?`.
                            let de = erase_indices(m.inner_mut(), d3.clone())
                                .map_err(|e| e.into_obj())?;
                            crate::elab::synthetic_m_vars::elab_term_and_synthesize(
                                m,
                                ps.clone(),
                                LOption::some(de),
                            )
                            .map(|e| e.into_obj())
                            .map_err(|e| e.into_obj())
                        });
                        with_pattern_elab_config(m, inner.into_obj()).map_err(|e| e.into_obj())
                    });
                    match tem::commit_if_no_errors_q(m, x.into_obj())?.get().cloned() {
                        Some(pattern) => {
                            let pattern = Expr::from_obj(pattern);
                            match find_discr_refinement_path(m.inner_mut(), pattern, d.clone())?
                                .get()
                                .cloned()
                            {
                                Some(path) => {
                                    crate::elab::term::term_elab_m::saved_state_restore(
                                        m,
                                        s.clone(),
                                        false,
                                    )?;
                                    return Ok(PatternResult::error(PatternElabException::mk(
                                        ex,
                                        Nat::from_u64(idx as u64),
                                        path,
                                    )));
                                }
                                None => {
                                    crate::elab::term::term_elab_m::saved_state_restore(
                                        m,
                                        s.clone(),
                                        false,
                                    )?;
                                    return Err(ex);
                                }
                            }
                        }
                        None => return Err(ex),
                    }
                }
            };
            match_type = slean_leanobj::instantiate::instantiate1(&b, &pattern);
            patterns.push(pattern);
        }
        Ok(PatternResult::ok(Prod::new(
            LArray::from_vec(patterns),
            match_type,
        )))
    })
}

/// `withElaboratedLHS patternVarDecls patternStxs lhsStx numDiscrs matchType k`: the patterns
/// elaborated and turned into dependent-elimination patterns, then `k` with the left-hand side.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.withElaboratedLHS", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn with_elaborated_lhs(
    m: &mut TermM<'_>,
    pattern_var_decls: LArray<PatternVarDecl>,
    pattern_stxs: LArray<Syntax>,
    lhs_stx: Syntax,
    num_discrs: Nat,
    match_type: Expr,
    k: Obj,
) -> Result<
    lean_types::init::prelude::Except<lean_types::lean::elab::r#match::PatternElabException, Obj>,
> {
    use lean_types::init::prelude::{ExceptApi, ExceptView};
    let (ls, mt) = (lhs_stx.clone(), match_type.clone());
    let (x, _scope_x) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            let (ps, nd, mt) = (pattern_stxs.clone(), num_discrs.clone(), mt.clone());
            let ls2 = ls.clone();
            tem::with_ref(m, &ls2, |m| elab_patterns(m, ps, nd, mt))
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        });
    let r = PatternResult::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        x.into_obj(),
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
    )?);
    let (patterns, match_type) = match r.view() {
        ExceptView::Error { a0 } => {
            return Ok(lean_types::init::prelude::Except::error(a0.clone()));
        }
        ExceptView::Ok { a0 } => (a0.fst().clone(), a0.snd().clone()),
        _ => unreachable!(),
    };
    let p2 = patterns.clone();
    trace_match(m, move || mcat(mtext("patterns: "), msg_of_exprs(&p2)))?;
    let (kk, _scope_kk) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        3,
        move |m, args| {
            let mut it = args.into_iter();
            let local_decls = LArray::<lean_types::lean::local_context::LocalDecl>::from_obj(
                it.next().expect("the local declarations"),
            );
            let patterns = LArray::<Pattern>::from_obj(it.next().expect("the patterns"));
            let match_type = it.next().expect("the match type");
            let alt_lhs = AltLHS::mk(
                lhs_stx.clone(),
                LList::from_vec(local_decls.iter().cloned().collect()),
                LList::from_vec(patterns.iter().cloned().collect()),
            );
            Closure::from_obj(k.clone()).call(m, vec![alt_lhs.into_obj(), match_type])
        },
    );
    let r = with_dep_elim_patterns(m, pattern_var_decls, patterns, match_type, kk.into_obj())?;
    Ok(lean_types::init::prelude::Except::ok(r))
}

/// `withLocalInstances decls k` in `TermElabM`: `k` with the class-typed declarations registered
/// as local instances (once each).
fn with_local_instances_t<T>(
    m: &mut TermM<'_>,
    decls: &LList<lean_types::lean::local_context::LocalDecl>,
    k: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
    let ctx = m.inner().ctx().clone();
    let mut local_insts: Vec<LocalInstance> = ctx.local_instances().iter().cloned().collect();
    let size = local_insts.len();
    for decl in decls.iter() {
        if crate::data::vocab::local_context::is_implementation_detail(decl) {
            continue;
        }
        let ty = crate::data::vocab::local_context::ty(decl);
        if let Some(class_name) = crate::meta::basic_misc::exports::is_class_q(m.inner_mut(), ty)?
            .get()
            .cloned()
        {
            let id = crate::data::vocab::local_context::fvar_id(decl);
            if !local_insts
                .iter()
                .any(|li| fvar_id_eq(&crate::data::vocab::expr::fvar_id_bang(li.fvar()), &id))
            {
                local_insts.push(LocalInstance::mk(
                    class_name,
                    crate::data::vocab::local_context::to_expr(decl.clone()),
                ));
            }
        }
    }
    if local_insts.len() == size {
        k(m)
    } else {
        let ctx = MetaContextApi::with_local_instances(ctx, LArray::from_vec(local_insts));
        tem::with_meta_ctx(m, &ctx, k)
    }
}

type AltResult = lean_types::init::prelude::Except<
    lean_types::lean::elab::r#match::PatternElabException,
    Prod<AltLHS, Expr>,
>;

/// `elabMatchAltView discrs alt matchType toClear`: one alternative elaborated (its pattern
/// variables, left-hand side, equations and right-hand side).
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltView", boxed)]
pub fn elab_match_alt_view(
    m: &mut TermM<'_>,
    discrs: LArray<Discr>,
    alt: MatchAltView,
    match_type: Expr,
    to_clear: LArray<lean_types::lean::expr::FVarId>,
) -> Result<AltResult> {
    let rf = alt.r#ref().clone();
    tem::with_ref(m, &rf, move |m| {
        let p = crate::elab_decl::pattern_var::collect_pattern_vars(
            m,
            &LList::from_vec(vec![TERM_KIND.get().clone()]),
            alt,
        )?;
        let (pattern_vars, alt) = (p.fst().clone(), p.snd().clone());
        let pv2 = pattern_vars.clone();
        trace_match(m, move || {
            let ms: Vec<MessageData> = pv2
                .iter()
                .map(|s| crate::data::vocab::message_format::of_syntax(s.clone()))
                .collect();
            mcat(
                mtext("patternVars: "),
                crate::data::vocab::message::message_of_list(LList::from_vec(ms)),
            )
        })?;
        let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
            1,
            move |m, args| {
                let pattern_var_decls = LArray::<PatternVarDecl>::from_obj(
                    args.into_iter()
                        .next()
                        .expect("the pattern variable declarations"),
                );
                let (discrs, alt, match_type, to_clear) = (
                    discrs.clone(),
                    alt.clone(),
                    match_type.clone(),
                    to_clear.clone(),
                );
                elab_match_alt_view_lhs(m, discrs, alt, match_type, to_clear, pattern_var_decls)
                    .map(|r| r.into_obj())
                    .map_err(|e| e.into_obj())
            },
        );
        let r = with_pattern_vars(m, pattern_vars, k.into_obj())?;
        Ok(AltResult::from_obj(r))
    })
}

/// The `withPatternVars` continuation of `elabMatchAltView`.
fn elab_match_alt_view_lhs(
    m: &mut TermM<'_>,
    discrs: LArray<Discr>,
    alt: MatchAltView,
    match_type: Expr,
    to_clear: LArray<lean_types::lean::expr::FVarId>,
    pattern_var_decls: LArray<PatternVarDecl>,
) -> Result<AltResult> {
    use lean_types::init::prelude::{ExceptApi, ExceptView};
    let rhs_stx = alt.rhs().clone();
    let num_discrs = Nat::from_u64(discrs.len() as u64);
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        2,
        move |m, args| {
            let mut it = args.into_iter();
            let alt_lhs = AltLHS::from_obj(it.next().expect("the left-hand side"));
            let mt = Expr::from_obj(it.next().expect("the match type"));
            elab_match_alt_view_rhs(m, &discrs, &rhs_stx, &to_clear, alt_lhs, mt)
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let r = with_elaborated_lhs(
        m,
        pattern_var_decls,
        alt.patterns().clone(),
        alt.lhs().clone(),
        num_discrs,
        match_type,
        k.into_obj(),
    )?;
    Ok(match r.view() {
        ExceptView::Error { a0 } => AltResult::error(a0.clone()),
        ExceptView::Ok { a0 } => AltResult::ok(Prod::<AltLHS, Expr>::from_obj(a0.clone())),
        _ => unreachable!(),
    })
}

/// The `withElaboratedLHS` continuation of `elabMatchAltView`: the equations, the right-hand side
/// and its abstraction over the pattern variables.
fn elab_match_alt_view_rhs(
    m: &mut TermM<'_>,
    discrs: &LArray<Discr>,
    rhs_stx: &lean_types::init::prelude::TSyntax,
    to_clear: &LArray<lean_types::lean::expr::FVarId>,
    alt_lhs: AltLHS,
    match_type: Expr,
) -> Result<Prod<AltLHS, Expr>> {
    let (al, rs, tc, mt) = (
        alt_lhs.clone(),
        rhs_stx.clone(),
        to_clear.clone(),
        match_type,
    );
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let eqs = LArray::<Expr>::from_obj(args.into_iter().next().expect("the equations"));
            let (al, rs, tc, mt) = (al.clone(), rs.clone(), tc.clone(), mt.clone());
            let decls = al.fvar_decls().clone();
            with_local_instances_t(m, &decls, move |m| elab_alt_rhs(m, al, &rs, &tc, mt, eqs))
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let r = with_eqs(m, discrs.clone(), alt_lhs.patterns().clone(), k.into_obj())?;
    Ok(Prod::<AltLHS, Expr>::from_obj(r))
}

fn elab_alt_rhs(
    m: &mut TermM<'_>,
    alt_lhs: AltLHS,
    rhs_stx: &lean_types::init::prelude::TSyntax,
    to_clear: &LArray<lean_types::lean::expr::FVarId>,
    match_type: Expr,
    eqs: LArray<Expr>,
) -> Result<Prod<AltLHS, Expr>> {
    use lean_types::lean::elab::info_tree::types::{
        FVarAliasInfo, FVarAliasInfoApi, Info, InfoApi,
    };
    let mt2 = match_type.clone();
    trace_match(m, move || crate::m!("elabMatchAltView: ", mt2))?;
    let decls: Vec<lean_types::lean::local_context::LocalDecl> =
        alt_lhs.fvar_decls().iter().cloned().collect();
    let tcs: Vec<lean_types::lean::expr::FVarId> = to_clear.iter().cloned().collect();
    for (fvar, base_id) in decls.iter().rev().zip(tcs.iter().rev()) {
        let info = Info::of_f_var_alias_info(FVarAliasInfo::mk(
            crate::data::vocab::local_context::user_name(fvar),
            crate::data::vocab::local_context::fvar_id(fvar),
            base_id.clone(),
        ));
        crate::elab::info_tree::main::push_info_leaf(m, info);
    }
    let match_type = instantiate_mvars_meta(m.inner_mut(), match_type);
    let match_type2 = if is_mvar(&crate::data::vocab::expr::get_app_fn(&match_type)) {
        crate::meta::meta_basic::exports::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            Name::anonymous(),
        )?
    } else {
        match_type.clone()
    };
    let (rs, mt, mt2c, al, eqs2) = (
        rhs_stx.clone(),
        match_type.clone(),
        match_type2.clone(),
        alt_lhs.clone(),
        eqs.clone(),
    );
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            elab_alt_rhs_body(m, &al, &rs, &mt, &mt2c, &eqs2)
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        });
    let r = with_to_clear(m, to_clear.clone(), match_type2, k.into_obj())?;
    Ok(Prod::<AltLHS, Expr>::from_obj(r))
}

fn elab_alt_rhs_body(
    m: &mut TermM<'_>,
    alt_lhs: &AltLHS,
    rhs_stx: &lean_types::init::prelude::TSyntax,
    match_type: &Expr,
    match_type2: &Expr,
    eqs: &LArray<Expr>,
) -> Result<Prod<AltLHS, Expr>> {
    let rhs = tem::elab_term_ensuring_type(
        m,
        rhs_stx.raw().clone(),
        LOption::some(match_type2.clone()),
        true,
        true,
        LOption::none(),
    )?;
    let (a, b) = (match_type2.clone(), match_type.clone());
    let ok = full_approx_def_eq_t(m, move |m| {
        crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), a, b)
    })?;
    if !ok {
        let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
            m.inner_mut(),
            match_type2.clone(),
            match_type.clone(),
            LOption::none(),
            &LArray::new(),
        )?;
        return throw_error_m(m, mcat(mtext("Type mismatch: Alternative "), msg));
    }
    let mut xs: Vec<Expr> = alt_lhs
        .fvar_decls()
        .iter()
        .map(|d| crate::data::vocab::local_context::to_expr(d.clone()))
        .collect();
    xs.extend(eqs.iter().cloned());
    let rhs = if xs.is_empty() {
        crate::data::vocab::expr::mk_simple_thunk(rhs)
    } else {
        crate::meta::binding::exports::mk_lambda_fvars(
            m.inner_mut(),
            &LArray::from_vec(xs),
            rhs,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )?
    };
    let r2 = rhs.clone();
    trace_match(m, move || crate::m!("rhs: ", r2))?;
    Ok(Prod::new(alt_lhs.clone(), rhs))
}

static LEAN_REDUNDANT_MATCH_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["lean", "redundantMatchAlt"]));

/// `reportMatcherResultErrors altLHSS result`: the missing cases (the first
/// `match.maxCounterExamples`), else the redundant alternatives.
#[lean_obj::lean_export("Lean.Elab.Term.reportMatcherResultErrors", boxed)]
pub fn report_matcher_result_errors(
    m: &mut TermM<'_>,
    alt_lhss: &LList<AltLHS>,
    result: lean_types::lean::meta::r#match::basic::MatcherResult,
) -> Result<()> {
    use crate::core::rt::CoreOps;
    use lean_types::BoxedApi;
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::meta::r#match::basic::MatcherResultApi;
    let cexs = result.counter_examples().clone();
    if !cexs.is_empty() {
        let opt = crate::lean_globals::lean::meta::r#match::r#match::MAX_COUNTER_EXAMPLES.get();
        let default = opt
            .def_value()
            .to_u64()
            .map(|v| v as usize)
            .unwrap_or(usize::MAX);
        let max_cex =
            crate::core::rt::options::get_nat(m.inner().inner().options(), opt.name(), default);
        let (shown, truncated) = if cexs.len() > max_cex {
            (
                LArray::from_vec(cexs.iter().take(max_cex).cloned().collect()),
                true,
            )
        } else {
            (cexs, false)
        };
        let mut msg = mcat(
            mtext("Missing cases:\n"),
            crate::meta_match::match_::basic::exports::counter_examples_to_message_data(shown),
        );
        if truncated {
            msg = mcat(
                msg,
                crate::m!(
                    "\n(further cases omitted, increase `set_option match.maxCounterExamples ",
                    max_cex,
                    "` to see more)"
                ),
            );
        }
        let r = m.inner().inner().ref_();
        match slean_init::core_data::init::meta::defs::syntax_get_head_q(r)
            .get()
            .cloned()
        {
            None => {
                crate::core::rt::log::log_error(m, msg)?;
            }
            Some(head) => {
                tem::with_ref(m, &head, |m| crate::core::rt::log::log_error(m, msg))?;
            }
        }
        return Ok(());
    }
    let opt = crate::lean_globals::lean::elab::r#match::IGNORE_UNUSED_ALTS.get();
    let ignore = crate::core::rt::options::get_bool(
        m.inner().inner().options(),
        opt.name(),
        opt.def_value().get(),
    );
    if !(ignore || result.unused_alt_idxs().iter().next().is_none()) {
        for (i, alt) in alt_lhss.iter().enumerate() {
            if result
                .unused_alt_idxs()
                .iter()
                .any(|n| n.to_u64() == Some(i as u64))
            {
                let rf = alt.r#ref().clone();
                let alt = alt.clone();
                tem::with_ref(m, &rf, move |m| {
                    with_in_pattern(m, move |m| {
                        let alt2 = alt.clone();
                        let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                            lean_types::monad::TermFamily,
                        >(0, move |m, _| {
                            let mut pats = Vec::new();
                            for p in alt2.patterns().iter() {
                                let e = crate::meta_match::match_::basic::exports::pattern_to_expr(
                                    m.inner_mut(),
                                    p.clone(),
                                    false,
                                )
                                .map_err(|e| e.into_obj())?;
                                pats.push(crate::data::vocab::message_format::of_expr_port(e));
                            }
                            let pats = crate::data::vocab::message::message_join_sep(
                                LList::from_vec(pats),
                                mtext(", "),
                            );
                            crate::core::rt::log::log_error(
                                m,
                                crate::data::vocab::message::tag_with_error_name(
                                    mk_redundant_alternative_msg(
                                        LOption::none(),
                                        LOption::some(pats),
                                    ),
                                    LEAN_REDUNDANT_MATCH_ALT.get().clone(),
                                ),
                            )
                            .map(|()| Obj::boxed(0))
                            .map_err(|e| e.into_obj())
                        });
                        with_existing_local_decls_t(m, alt.fvar_decls().clone(), k.into_obj())
                    })
                })?;
            }
        }
    }
    Ok(())
}

static PUNIT_UNIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["PUnit", "unit"]));

/// `isMatchUnit? altLHSS rhss`: the body of the single alternative `| PUnit.unit => b` when it
/// does not use its argument.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.isMatchUnit?", boxed)]
pub fn is_match_unit_q(
    m: &mut MetaM<'_>,
    alt_lhss: &LList<AltLHS>,
    rhss: &LArray<Expr>,
) -> Result<LOption<Expr>> {
    use lean_types::lean::meta::r#match::basic::PatternView;
    let alts: Vec<AltLHS> = alt_lhss.iter().cloned().collect();
    if alts.len() != rhss.len() {
        return crate::meta::imports::panic_meta(
            m,
            "_private.Lean.Elab.Match.0.Lean.Elab.Term.isMatchUnit?",
            "Lean.Elab.Match",
            1071,
            2,
            "assertion violation: altLHSS.length == rhss.size\n  ",
        );
    }
    let [alt] = alts.as_slice() else {
        return Ok(LOption::none());
    };
    if alt.fvar_decls().iter().next().is_some() {
        return Ok(LOption::none());
    }
    let pats: Vec<Pattern> = alt.patterns().iter().cloned().collect();
    let [p] = pats.as_slice() else {
        return Ok(LOption::none());
    };
    match p.view() {
        PatternView::Ctor { ctor_name, .. } if name_beq(ctor_name, PUNIT_UNIT.get()) => {}
        _ => return Ok(LOption::none()),
    }
    let rhs0 = rhss.get(0).cloned().unwrap_or_else(|| {
        use lean_types::init::prelude::InhabitedApi;
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone()
    });
    Ok(match rhs0.view() {
        ExprView::Lam { body, .. } => {
            if has_loose_bvars(body) {
                LOption::none()
            } else {
                LOption::some(body.clone())
            }
        }
        _ => LOption::none(),
    })
}

/// `withLetDecl n type val k (nondep := nondep)` in `TermElabM` (as `withLetDeclImp`).
fn with_let_decl_t<T>(
    m: &mut TermM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    k: impl FnOnce(&mut TermM<'_>, Expr) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let fvar_id = crate::elab::binders::mk_fresh_fvar_id_typed(m)?;
    let ctx = m.inner().ctx().clone();
    let lctx = crate::data::vocab::local_context::mk_let_decl(
        ctx.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    );
    let fvar = crate::data::vocab::expr::mk_fvar(fvar_id);
    let ctx = MetaContextApi::with_lctx(ctx, lctx);
    tem::with_meta_ctx(m, &ctx, |m| with_new_fvar_t(m, fvar, ty, k))
}

/// `savePatternInfo p`: the info trees of the patterns' `patternWithRef` annotations (a free
/// variable outside an inaccessible pattern is a binder).
#[lean_obj::lean_export("Lean.Elab.Term.ToDepElimPattern.savePatternInfo", boxed)]
pub fn save_pattern_info(m: &mut TermM<'_>, p: Expr) -> Result<Expr> {
    save_pattern_info_go(m, p, false)
}

/// `savePatternInfo.go p` under `ReaderT Bool`: `inaccessible` is the reader's value.
fn save_pattern_info_go(m: &mut TermM<'_>, p: Expr, inaccessible: bool) -> Result<Expr> {
    use crate::elab::info_tree::main::InfoOrHole;
    match p.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (n, b, bi) = (binder_name.clone(), body.clone(), binder_info as u8);
            let d = save_pattern_info_go(m, binder_type.clone(), inaccessible)?;
            with_local_decl_t(m, n, bi, d, 0, |m, x| {
                let body = save_pattern_info_go(
                    m,
                    slean_leanobj::instantiate::instantiate1(&b, &x),
                    inaccessible,
                )?;
                crate::meta::binding::exports::mk_forall_fvars(
                    m.inner_mut(),
                    &LArray::from_vec(vec![x]),
                    body,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (n, b, bi) = (binder_name.clone(), body.clone(), binder_info as u8);
            let d = save_pattern_info_go(m, binder_type.clone(), inaccessible)?;
            with_local_decl_t(m, n, bi, d, 0, |m, x| {
                let body = save_pattern_info_go(
                    m,
                    slean_leanobj::instantiate::instantiate1(&b, &x),
                    inaccessible,
                )?;
                crate::meta::binding::exports::mk_lambda_fvars(
                    m.inner_mut(),
                    &LArray::from_vec(vec![x]),
                    body,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        }
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let (n, b, nd) = (decl_name.clone(), body.clone(), nondep);
            let t = save_pattern_info_go(m, r#type.clone(), inaccessible)?;
            let v = save_pattern_info_go(m, value.clone(), inaccessible)?;
            with_let_decl_t(m, n, t, v, nd, |m, x| {
                let e = save_pattern_info_go(
                    m,
                    slean_leanobj::instantiate::instantiate1(&b, &x),
                    inaccessible,
                )?;
                crate::meta::binding::exports::mk_let_fvars(
                    m.inner_mut(),
                    &LArray::from_vec(vec![x]),
                    e,
                    true,
                    false,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        }
        ExprView::App { r#fn: f, arg: a } => {
            let (f, a) = (f.clone(), a.clone());
            let f = save_pattern_info_go(m, f, inaccessible)?;
            let a = save_pattern_info_go(m, a, inaccessible)?;
            Ok(crate::data::vocab::expr::mk_app(f, a))
        }
        ExprView::Proj { r#struct: expr, .. } => {
            let b = save_pattern_info_go(m, expr.clone(), inaccessible)?;
            Ok(crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(p.clone(), b))
        }
        ExprView::Mdata { data_0: data, expr } => {
            let (k, b) = (data.clone(), expr.clone());
            if crate::data::vocab::expr3::inaccessible_q(&p)
                .get()
                .is_some()
            {
                let b = save_pattern_info_go(m, b, true)?;
                Ok(crate::data::vocab::expr::mk_mdata(k, b))
            } else if let Some(sp) = crate::data::vocab::expr3::pattern_with_ref_q(&p)
                .get()
                .cloned()
            {
                let (stx, p2) = (sp.fst().clone(), sp.snd().clone());
                let (stx1, stx2) = (stx.clone(), stx);
                crate::elab::info_tree::main::with_info_context_(
                    m,
                    |m| save_pattern_info_go(m, p2, inaccessible),
                    |m, p: &Expr| {
                        let is_binder = crate::data::vocab::expr::is_fvar(p) && !inaccessible;
                        let r = tem::mk_term_info(
                            m,
                            Name::anonymous(),
                            stx1,
                            p.clone(),
                            LOption::none(),
                            LOption::none(),
                            is_binder,
                            false,
                        )?;
                        Ok(match r.view() {
                            lean_types::init::core::SumView::Inl { val } => {
                                InfoOrHole::Info(val.clone())
                            }
                            lean_types::init::core::SumView::Inr { val } => {
                                InfoOrHole::Hole(val.clone())
                            }
                            _ => unreachable!(),
                        })
                    },
                    |m| {
                        tem::mk_partial_term_info(
                            m,
                            Name::anonymous(),
                            stx2,
                            LOption::none(),
                            LOption::none(),
                        )
                    },
                )
            } else {
                let b = save_pattern_info_go(m, b, inaccessible)?;
                Ok(crate::data::vocab::expr::mk_mdata(k, b))
            }
        }
        _ => Ok(p),
    }
}

/// `` `(_) `` at the current reference: `Lean.Parser.Term.hole` with the atom `_`.
fn quote_hole(m: &TermM<'_>) -> Syntax {
    use crate::core::rt::CoreOps;
    let info = slean_init::core_data::init::prelude::source_info_from_ref(
        &m.inner().inner().ref_(),
        false,
    );
    let atom = Syntax::atom(info.clone(), LString::new("_"));
    slean_init::core_data::init::prelude::syntax_node1(info, TERM_HOLE.get().clone(), atom)
}

/// `checkNumPatterns numDiscrs patternStxs`: too few patterns are logged and padded with holes,
/// too many are an error.
#[lean_obj::lean_export("Lean.Elab.Term.checkNumPatterns", boxed)]
pub fn check_num_patterns(
    m: &mut TermM<'_>,
    num_discrs: Nat,
    pattern_stxs: LArray<Syntax>,
) -> Result<LArray<Syntax>> {
    use crate::core::rt::CoreOps;
    let n = nat_usize_m(&num_discrs);
    let size = pattern_stxs.len();
    if size < n {
        let r = m.inner().inner().ref_();
        let pats: Vec<Syntax> = pattern_stxs.iter().cloned().collect();
        let msg = incorrect_number_of_patterns_msg("Not enough", &num_discrs, size, &pats);
        crate::core::rt::log::log_error_at(m.inner_mut(), &r, msg)?;
        let mut out: Vec<Syntax> = pattern_stxs.iter().cloned().collect();
        for _ in 0..(n - size) {
            out.push(quote_hole(m));
        }
        return Ok(LArray::from_vec(out));
    } else if size > n {
        let r = m.inner().inner().ref_();
        let pats: Vec<Syntax> = pattern_stxs.iter().cloned().collect();
        let msg = incorrect_number_of_patterns_msg("Too many", &num_discrs, size, &pats);
        return crate::elab::port_util::throw_error_at(m.inner_mut(), &r, msg);
    }
    Ok(pattern_stxs)
}

static TERM_GENERALIZING_PARAM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "generalizingParam"]));
static TERM_TRUE_VAL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "trueVal"]));
static TERM_FALSE_VAL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "falseVal"]));
static TERM_MATCH_ALTS_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));

/// `getMatchGeneralizing? stx`: the `(generalizing := true|false)` option of a `match`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.getMatchGeneralizing?")]
pub fn get_match_generalizing_q(stx: Syntax) -> LOption<lean_types::Boxed<bool>> {
    use lean_types::BoxedApi;
    if !is_of_kind(&stx, TERM_MATCH.get()) {
        return LOption::none();
    }
    let opt = arg(&stx, 1);
    if !is_node_of_null(&opt, 1) {
        return LOption::none();
    }
    let g = arg(&opt, 0);
    if !is_of_kind(&g, TERM_GENERALIZING_PARAM.get()) {
        return LOption::none();
    }
    let v = arg(&g, 3);
    let value = is_of_kind(&v, TERM_TRUE_VAL.get());
    if !value && !is_of_kind(&v, TERM_FALSE_VAL.get()) {
        return LOption::none();
    }
    let motive = arg(&stx, 2);
    if !(is_none_stx(&motive) || is_node_of_null(&motive, 1)) {
        return LOption::none();
    }
    if !is_of_kind(&arg(&stx, 5), TERM_MATCH_ALTS_KIND.get()) {
        return LOption::none();
    }
    LOption::some(lean_types::Boxed::new(value))
}

static TERM_LET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "let"]));
static TERM_LET_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letConfig"]));
static TERM_LET_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letDecl"]));
static TERM_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static TERM_LET_ID: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letId"]));

/// `expandSimpleMatch stx discr lhsVar rhs expectedType?`: `match discr with | x => rhs`
/// elaborated as `let x := discr; rhs`.
#[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.expandSimpleMatch", boxed)]
pub fn expand_simple_match(
    m: &mut TermM<'_>,
    stx: Syntax,
    discr: lean_types::init::prelude::TSyntax,
    lhs_var: lean_types::init::prelude::TSyntax,
    rhs: lean_types::init::prelude::TSyntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let (discr, lhs_var, rhs) = (
        discr.raw().clone(),
        lhs_var.raw().clone(),
        rhs.raw().clone(),
    );
    use crate::core::rt::CoreOps;
    use lean_types::init::prelude::SyntaxApi;
    // `(let $lhsVar := $discr; $rhs)
    let info = slean_init::core_data::init::prelude::source_info_from_ref(
        &m.inner().inner().ref_(),
        false,
    );
    let empty = <Syntax as SyntaxApi>::node(info.clone(), NULL_KIND.get().clone(), LArray::new());
    let let_config = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        TERM_LET_CONFIG.get().clone(),
        empty.clone(),
    );
    let let_id = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        TERM_LET_ID.get().clone(),
        lhs_var,
    );
    let let_id_decl = slean_init::core_data::init::prelude::syntax_node5(
        info.clone(),
        TERM_LET_ID_DECL.get().clone(),
        let_id,
        empty.clone(),
        empty,
        Syntax::atom(info.clone(), LString::new(":=")),
        discr,
    );
    let let_decl = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        TERM_LET_DECL.get().clone(),
        let_id_decl,
    );
    let new_stx = slean_init::core_data::init::prelude::syntax_node5(
        info.clone(),
        TERM_LET.get().clone(),
        Syntax::atom(info.clone(), LString::new("let")),
        let_config,
        let_decl,
        Syntax::atom(info, LString::new(";")),
        rhs,
    );
    let ns = new_stx.clone();
    with_macro_expansion_t(m, stx, new_stx, move |m| {
        tem::elab_term(m, ns, expected_type_q, true, true)
    })
}

static TERM_SYNTHETIC_HOLE_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "syntheticHole"]));
static TERM_LET_MVAR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letMVar"]));
static X_NAME: LeanLazy<Name> = LeanLazy::new(|| name_of(&["x"]));

/// `withFreshMacroScope x` in `TermElabM` (`Core.withFreshMacroScope`).
fn with_fresh_macro_scope_t<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::core_m::{
        ColdApi, ContextApi as CoreContextApi, StateApi as CoreStateApi,
    };
    let core = m.inner_mut().inner_mut();
    let fresh = core.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    core.state().update(|s| s.with_next_macro_scope(next));
    let ctx = core.ctx().clone();
    let cold = crate::core::rt::core_m::copy_of(ctx.to_cold()).with_curr_macro_scope(fresh);
    let ctx = CoreContextApi::with_to_cold(ctx, cold);
    m.with_inner(|meta| meta.map_inner(|c| c.rebind(&ctx)), |m| x(m))
}

/// The pieces of `` `(?x) `` at the current reference and macro scope: the source info, the `?`
/// atom and the hygienic identifier `x`.
fn quote_synthetic_hole_x(
    m: &TermM<'_>,
) -> (lean_types::init::prelude::SourceInfo, Syntax, Syntax) {
    use crate::core::rt::CoreOps;
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    let core = m.inner().inner();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&core.ref_(), false);
    let q = Syntax::atom(info.clone(), LString::new("?"));
    let ctx = CoreContextApi::to_cold(core.ctx());
    let val = slean_init::core_data::init::prelude::add_macro_scope(
        ctx.quot_context().clone(),
        X_NAME.get().clone(),
        ctx.curr_macro_scope().clone(),
    );
    let id = <Syntax as SyntaxApi>::ident(
        info.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new("x")),
        val,
        LList::from_vec(Vec::new()),
    );
    (info, q, id)
}

/// `expandNonAtomicDiscrs? matchStx`: without an explicit motive, the non-atomic discriminants
/// become `let_mvar% ?x := discr; …` around the `match` on `?x`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.expandNonAtomicDiscrs?",
    boxed
)]
pub fn expand_non_atomic_discrs_q(m: &mut TermM<'_>, match_stx: Syntax) -> Result<LOption<Syntax>> {
    let match_opt_motive = get_match_opt_motive(&match_stx);
    if !is_none_stx(&match_opt_motive) {
        return Ok(LOption::none());
    }
    let discrs = get_discrs(&match_stx);
    let mut all_local = true;
    for discr in discrs.iter() {
        if !is_atomic_discr(m, arg(discr, 1))? {
            all_local = false;
            break;
        }
    }
    if all_local {
        return Ok(LOption::none());
    }
    let discrs: Vec<Syntax> = discrs.iter().cloned().collect();
    let r = expand_non_atomic_discrs_loop(m, &match_stx, &discrs, Vec::new())?;
    Ok(LOption::some(r))
}

/// `expandNonAtomicDiscrs?.loop discrs discrsNew`.
fn expand_non_atomic_discrs_loop(
    m: &mut TermM<'_>,
    match_stx: &Syntax,
    discrs: &[Syntax],
    mut discrs_new: Vec<Syntax>,
) -> Result<Syntax> {
    let Some((discr, rest)) = discrs.split_first() else {
        let sep = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(match_stx, false),
            LString::new(", "),
        );
        let discrs = slean_init::core_data::init::meta::defs::syntax_mk_sep(
            &LArray::from_vec(discrs_new),
            sep,
        );
        return Ok(slean_init::core_data::init::syntax::syntax_set_arg(
            match_stx.clone(),
            &Nat::from_u64(3),
            discrs,
        ));
    };
    let term = arg(discr, 1);
    if is_atomic_discr(m, term.clone())? {
        discrs_new.push(discr.clone());
        return expand_non_atomic_discrs_loop(m, match_stx, rest, discrs_new);
    }
    with_fresh_macro_scope_t(m, |m| {
        let (info, q, id) = quote_synthetic_hole_x(m);
        let hole = slean_init::core_data::init::prelude::syntax_node2(
            info.clone(),
            TERM_SYNTHETIC_HOLE_KIND.get().clone(),
            q.clone(),
            id.clone(),
        );
        let discr_new = slean_init::core_data::init::syntax::syntax_set_arg(
            discr.clone(),
            &Nat::from_u64(1),
            hole,
        );
        discrs_new.push(discr_new);
        let r = expand_non_atomic_discrs_loop(m, match_stx, rest, discrs_new)?;
        Ok(slean_init::core_data::init::prelude::syntax_node7(
            info.clone(),
            TERM_LET_MVAR.get().clone(),
            Syntax::atom(info.clone(), LString::new("let_mvar%")),
            q,
            id,
            Syntax::atom(info.clone(), LString::new(":=")),
            term,
            Syntax::atom(info, LString::new(";")),
            r,
        ))
    })
}

static TERM_NOMATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "nomatch"]));
static TERM_NOFUN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "nofun"]));
static TERM_FUN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "fun"]));
static TERM_BASIC_FUN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "basicFun"]));
static TERM_MATCH_DISCR_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));
static A_NAME: LeanLazy<Name> = LeanLazy::new(|| name_of(&["a"]));

fn null_node(info: lean_types::init::prelude::SourceInfo, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    <Syntax as SyntaxApi>::node(info, NULL_KIND.get().clone(), LArray::from_vec(args))
}

/// `elabNoMatch`: `nomatch discrs,*`, a `match` without alternatives (non-atomic discriminants
/// first bound with `let_mvar%`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.nomatch",
    decl = "Lean.Elab.Term.elabNoMatch",
    lean_src = "Lean/Elab/Match.lean:1242",
    range = "1242:31-1271:31",
    selection = "1242:35-1242:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabNoMatch", boxed)]
pub fn elab_no_match(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if !is_of_kind(&stx, TERM_NOMATCH.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let discrs: Vec<Syntax> = get_args(&arg(&stx, 1)).iter().step_by(2).cloned().collect();
    let mut all_atomic = true;
    for discr in &discrs {
        if !is_atomic_discr(m, discr.clone())? {
            all_atomic = false;
            break;
        }
    }
    if all_atomic {
        let expected_type = wait_expected_type(m, expected_type_q)?;
        for discr in &discrs {
            let d = tem::elab_term(m, discr.clone(), LOption::none(), true, true)?;
            let d_type =
                crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), d.clone())?;
            if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), ELAB_MATCH.get()) {
                let t = instantiate_mvars_meta(m.inner_mut(), d_type.clone());
                crate::core::rt::trace::add_trace(
                    m,
                    ELAB_MATCH.get(),
                    crate::m!("discr ", d, " : ", t),
                )?;
            }
            crate::elab::term::term_elab_m::try_postpone_if_mvar(m, d_type)?;
        }
        let none_info = lean_types::init::prelude::SourceInfo::none();
        let discrs: Vec<Syntax> = discrs
            .iter()
            .map(|d| {
                use lean_types::init::prelude::SyntaxApi;
                <Syntax as SyntaxApi>::node(
                    none_info.clone(),
                    TERM_MATCH_DISCR_KIND.get().clone(),
                    LArray::from_vec(vec![null_node(none_info.clone(), Vec::new()), d.clone()]),
                )
            })
            .collect();
        return elab_match_aux(
            m,
            LOption::none(),
            LArray::from_vec(discrs),
            LArray::new(),
            null_node(none_info, Vec::new()),
            expected_type,
        );
    }
    let stx_new = elab_no_match_loop(m, &stx, &discrs, Vec::new())?;
    let sn = stx_new.clone();
    with_macro_expansion_t(m, stx, stx_new, move |m| {
        tem::elab_term(m, sn, expected_type_q, true, true)
    })
}

/// `elabNoMatch.loop discrs discrsNew`.
fn elab_no_match_loop(
    m: &mut TermM<'_>,
    stx: &Syntax,
    discrs: &[Syntax],
    mut discrs_new: Vec<Syntax>,
) -> Result<Syntax> {
    let Some((discr, rest)) = discrs.split_first() else {
        let sep = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(stx, false),
            LString::new(", "),
        );
        let discrs = slean_init::core_data::init::meta::defs::syntax_mk_sep(
            &LArray::from_vec(discrs_new),
            sep,
        );
        return Ok(slean_init::core_data::init::syntax::syntax_set_arg(
            stx.clone(),
            &Nat::from_u64(1),
            discrs,
        ));
    };
    if is_atomic_discr(m, discr.clone())? {
        discrs_new.push(discr.clone());
        return elab_no_match_loop(m, stx, rest, discrs_new);
    }
    with_fresh_macro_scope_t(m, |m| {
        let (info, q, id) = quote_synthetic_hole_x(m);
        let discr_new = slean_init::core_data::init::prelude::syntax_node2(
            info.clone(),
            TERM_SYNTHETIC_HOLE_KIND.get().clone(),
            q.clone(),
            id.clone(),
        );
        discrs_new.push(discr_new);
        let r = elab_no_match_loop(m, stx, rest, discrs_new)?;
        Ok(slean_init::core_data::init::prelude::syntax_node7(
            info.clone(),
            TERM_LET_MVAR.get().clone(),
            Syntax::atom(info.clone(), LString::new("let_mvar%")),
            q,
            id,
            Syntax::atom(info.clone(), LString::new(":=")),
            discr.clone(),
            Syntax::atom(info, LString::new(";")),
            r,
        ))
    })
}

/// `elabNoFun`: `nofun`, i.e. `fun a₁ … aₙ => nomatch a₁, …, aₙ` over the expected type's binders.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.nofun",
    decl = "Lean.Elab.Term.elabNoFun",
    lean_src = "Lean/Elab/Match.lean:1273",
    range = "1273:29-1281:31",
    selection = "1273:33-1273:42"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabNoFun", boxed)]
pub fn elab_no_fun(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    use crate::core::rt::CoreOps;
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    if !is_of_kind(&stx, TERM_NOFUN.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let expected_type = wait_expected_type(m, expected_type_q.clone())?;
    let (_, args, _) = telescope_ctx(m.inner_mut(), |mm, k| {
        crate::meta::scoped::exports::forall_telescope_reducing_imp(
            mm,
            expected_type.clone(),
            k,
            false,
            false,
        )
    })?;
    let mut binders: Vec<Syntax> = Vec::with_capacity(args.len());
    for _ in 0..args.len() {
        let b = with_fresh_macro_scope_t(m, |m| {
            // `(a)
            let core = m.inner().inner();
            let info =
                slean_init::core_data::init::prelude::source_info_from_ref(&core.ref_(), false);
            let cold = CoreContextApi::to_cold(core.ctx());
            let val = slean_init::core_data::init::prelude::add_macro_scope(
                cold.quot_context().clone(),
                A_NAME.get().clone(),
                cold.curr_macro_scope().clone(),
            );
            Ok(<Syntax as SyntaxApi>::ident(
                info,
                slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(
                    "a",
                )),
                val,
                LList::from_vec(Vec::new()),
            ))
        })?;
        binders.push(b);
    }
    // `(fun%$tk $binders* => nomatch%$tk $binders,*)
    let info = slean_init::core_data::init::prelude::source_info_from_ref(
        &m.inner().inner().ref_(),
        false,
    );
    let tk_info = slean_init::core_data::init::prelude::source_info_from_ref(&stx, true);
    let fun_atom = Syntax::atom(tk_info.clone(), LString::new("fun"));
    let binders_node = null_node(info.clone(), binders.clone());
    let empty = null_node(info.clone(), Vec::new());
    let arrow = Syntax::atom(info.clone(), LString::new("=>"));
    let nomatch_atom = Syntax::atom(tk_info, LString::new("nomatch"));
    let sep = Syntax::atom(
        lean_types::init::prelude::SourceInfo::none(),
        LString::new(","),
    );
    let discrs =
        slean_init::core_data::init::meta::defs::mk_sep_array(&LArray::from_vec(binders), sep);
    let discrs_node = null_node(info.clone(), discrs.iter().cloned().collect());
    let nomatch = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        TERM_NOMATCH.get().clone(),
        nomatch_atom,
        discrs_node,
    );
    let basic_fun = slean_init::core_data::init::prelude::syntax_node4(
        info.clone(),
        TERM_BASIC_FUN.get().clone(),
        binders_node,
        empty,
        arrow,
        nomatch,
    );
    let stx_new = slean_init::core_data::init::prelude::syntax_node2(
        info,
        TERM_FUN.get().clone(),
        fun_atom,
        basic_fun,
    );
    let sn = stx_new.clone();
    with_macro_expansion_t(m, stx, stx_new, move |m| {
        tem::elab_term(m, sn, expected_type_q, true, true)
    })
}

/// `elabMatchAltViews.loop discrs toClear matchType altViews first?`: the "discriminant refinement"
/// loop. A pattern whose type mismatch an index could fix adds that index (and its dependencies)
/// as new discriminants, with `?x` or `_` patterns, and the alternatives are elaborated again.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.elabMatchAltViews.loop",
    boxed
)]
pub fn elab_match_alt_views_loop(
    m: &mut TermM<'_>,
    generalizing_q: LOption<lean_types::Boxed<bool>>,
    discrs: LArray<Discr>,
    to_clear: LArray<lean_types::lean::expr::FVarId>,
    match_type: Expr,
    alt_views: LArray<MatchAltView>,
    first_q: LOption<SavedFirst>,
) -> Result<AltsResult> {
    use crate::core::rt::CoreOps;
    use lean_types::BoxedApi;
    use lean_types::init::prelude::{ExceptView, SyntaxApi};
    use lean_types::lean::elab::r#match::{DiscrApi, GeneralizeResultApi, PatternElabExceptionApi};
    let s = crate::elab::term::term_elab_m::save_state(m)?;
    let g = generalize(
        m,
        discrs.clone(),
        match_type.clone(),
        alt_views.clone(),
        generalizing_q.clone(),
    )?;
    let (discrs2, to_clear2, match_type2, alt_views2, refined) = (
        g.discrs().clone(),
        g.to_clear().clone(),
        g.match_type().clone(),
        g.alt_views().clone(),
        g.refined(),
    );
    let all_clear: LArray<lean_types::lean::expr::FVarId> =
        LArray::from_vec(to_clear.iter().chain(to_clear2.iter()).cloned().collect());
    let mut alts: Vec<Prod<AltLHS, Expr>> = Vec::with_capacity(alt_views2.len());
    let mut error = None;
    for alt_view in alt_views2.iter() {
        let r = elab_match_alt_view(
            m,
            discrs2.clone(),
            alt_view.clone(),
            match_type2.clone(),
            all_clear.clone(),
        )?;
        match r.view() {
            ExceptView::Ok { a0 } => alts.push(a0.clone()),
            ExceptView::Error { a0 } => {
                error = Some(a0.clone());
                break;
            }
            _ => unreachable!(),
        }
    }
    let Some(err) = error else {
        let refined = first_q.get().is_some() || refined;
        return Ok(Prod::new(
            discrs2,
            Prod::new(
                match_type2,
                Prod::new(LArray::from_vec(alts), lean_types::Boxed::new(refined)),
            ),
        ));
    };
    let (pattern_idx, path_to_index, ex) = (
        nat_usize_m(err.pattern_idx()),
        err.path_to_index().clone(),
        err.ex().clone(),
    );
    let discr = discrs.get(pattern_idx).cloned().unwrap_or_else(|| {
        use lean_types::init::prelude::InhabitedApi;
        crate::lean_globals::lean::elab::r#match::INST_INHABITED_DISCR
            .get()
            .default()
            .clone()
    });
    let Some(index) = get_index_to_include_q(m, discr.expr().clone(), &path_to_index)?
        .get()
        .cloned()
    else {
        let first = update_first(m, first_q, ex)?;
        throw_ex(m, first)?;
        unreachable!("throwEx throws");
    };
    let i2 = index.clone();
    trace_match(m, move || crate::m!("index to include: ", i2))?;
    for d in discrs.iter() {
        if crate::meta::meta_basic::exports::is_expr_def_eq(
            m.inner_mut(),
            d.expr().clone(),
            index.clone(),
        )? {
            let first = update_first(m, first_q, ex)?;
            throw_ex(m, first)?;
            unreachable!("throwEx throws");
        }
    }
    let first = update_first(m, first_q, ex)?;
    crate::elab::term::term_elab_m::saved_state_restore(m, s, true)?;
    let discr_exprs: LArray<Expr> =
        LArray::from_vec(discrs.iter().map(|d| d.expr().clone()).collect());
    let indices = collect_deps(m, &LArray::from_vec(vec![index]), &discr_exprs)?;
    let mt = match_type.clone();
    let idx2 = indices.clone();
    let match_type =
        match tem::try_catch(m, move |m| update_match_type(m, &idx2, mt), |_, ex| Err(ex)) {
            Ok(t) => t,
            Err(_) => {
                throw_ex(m, first.clone())?;
                unreachable!("throwEx throws");
            }
        };
    let r = m.inner().inner().ref_();
    let i3 = indices.clone();
    trace_match(m, move || {
        mcat(
            mtext("new indices to add as discriminants: "),
            msg_of_exprs(&i3),
        )
    })?;
    let mk_hole = |r: &Syntax| -> Syntax {
        let atom = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(r, false),
            LString::new("_"),
        );
        <Syntax as SyntaxApi>::node(
            lean_types::init::prelude::SourceInfo::none(),
            TERM_HOLE.get().clone(),
            LArray::from_vec(vec![atom]),
        )
    };
    let mut wildcards: Vec<Syntax> = Vec::with_capacity(indices.len());
    for index in indices.iter() {
        if let ExprView::Fvar { fvar_id } = index.view() {
            let local_decl =
                crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id.clone())?;
            let user_name = crate::data::vocab::local_context::user_name(&local_decl);
            if slean_init::core_data::init::prelude::name_has_macro_scopes(&user_name) {
                wildcards.push(mk_hole(&r));
            } else {
                let id =
                    slean_init::core_data::init::meta::defs::mk_ident_from(&r, user_name, false)
                        .raw()
                        .clone();
                // `(?$id)
                let info = slean_init::core_data::init::prelude::source_info_from_ref(
                    &m.inner().inner().ref_(),
                    false,
                );
                wildcards.push(slean_init::core_data::init::prelude::syntax_node2(
                    info.clone(),
                    TERM_SYNTHETIC_HOLE_KIND.get().clone(),
                    Syntax::atom(info, LString::new("?")),
                    id,
                ));
            }
        } else {
            wildcards.push(mk_hole(&r));
        }
    }
    let alt_views: LArray<MatchAltView> = LArray::from_vec(
        alt_views
            .iter()
            .map(|av| {
                let pats: Vec<Syntax> = wildcards
                    .iter()
                    .cloned()
                    .chain(av.patterns().iter().cloned())
                    .collect();
                av.clone().with_patterns(LArray::from_vec(pats))
            })
            .collect(),
    );
    let mut ind_discrs: Vec<Discr> = Vec::with_capacity(indices.len());
    for i in indices.iter() {
        match discr.h_q().get() {
            None => ind_discrs.push(Discr::mk(i.clone(), LOption::none())),
            Some(h) => {
                let h = mk_fresh_discr_ident_from(m.inner_mut().inner_mut(), h)?;
                ind_discrs.push(Discr::mk(i.clone(), LOption::some(h)));
            }
        }
    }
    let discrs: LArray<Discr> = LArray::from_vec(
        ind_discrs
            .into_iter()
            .chain(discrs.iter().cloned())
            .collect(),
    );
    let index_fvar_ids: Vec<lean_types::lean::expr::FVarId> = indices
        .iter()
        .filter_map(|e| match e.view() {
            ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
            _ => None,
        })
        .collect();
    let to_clear = LArray::from_vec(to_clear.iter().cloned().chain(index_fvar_ids).collect());
    elab_match_alt_views_loop(
        m,
        generalizing_q,
        discrs,
        to_clear,
        match_type,
        alt_views,
        LOption::some(first),
    )
}

/// `ToDepElimPattern.main.pack patternVars ps matchType`: the pattern variables abstracted over
/// the packed match type and patterns, the anonymous metavariables first named after the
/// constructor parameters they stand for (the names reset afterwards).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.main.pack",
    boxed
)]
pub fn main_pack(
    m: &mut MetaM<'_>,
    pattern_vars: LArray<Expr>,
    ps: LArray<Expr>,
    match_type: Expr,
) -> Result<Expr> {
    let mut mvar_ids: Vec<lean_types::lean::expr::MVarId> = Vec::new();
    let r = (|| -> Result<Expr> {
        for p in ps.iter().collect::<Vec<_>>().into_iter().rev() {
            let e = crate::meta::transform::exports::erase_pattern_ref_annotations(
                m.inner_mut(),
                p.clone(),
            )?;
            let ids = crate::meta::for_each_expr::exports::set_mvar_user_names_at(
                m,
                e,
                pattern_vars.clone(),
            )?;
            mvar_ids.extend(ids.iter().cloned());
        }
        let body = pack_match_type_patterns(m, match_type, &ps)?;
        crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &pattern_vars,
            body,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Default,
        )
    })();
    crate::meta::for_each_expr::exports::reset_mvar_user_names(m, &LArray::from_vec(mvar_ids))?;
    r
}

/// `ToDepElimPattern.mkPatternRefMap e`: `b ↦ e'` for each `patternWithRef` subterm `e'` of `e`
/// annotating `b` (an `Expr.forEachWhere` traversal with the original's pointer cache of 8191
/// slots; a later annotation of the same term wins).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Match.0.Lean.Elab.Term.ToDepElimPattern.mkPatternRefMap"
)]
pub fn mk_pattern_ref_map(e: Expr) -> Obj {
    use slean_rt::containers::hash_map::HashMapExt;
    type ExprMap = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr>;
    const CACHE_SIZE: usize = 8192 - 1;
    struct State {
        visited: Vec<Option<Expr>>,
        checked: std::collections::HashMap<u64, Vec<Expr>>,
        map: ExprMap,
    }
    fn go(st: &mut State, e: &Expr) {
        let h = e.as_obj().addr();
        let i = h % CACHE_SIZE;
        if st.visited[i]
            .as_ref()
            .is_some_and(|k| k.as_obj().addr() == h)
        {
            return;
        }
        st.visited[i] = Some(e.clone());
        if crate::data::vocab::expr3::is_pattern_with_ref(e) {
            let bucket = st
                .checked
                .entry(crate::data::vocab::expr::hash(e))
                .or_default();
            if !bucket
                .iter()
                .any(|x| slean_leanobj::expr_eq::expr_eqv(x, e))
            {
                bucket.push(e.clone());
                if let Some(p) = crate::data::vocab::expr3::pattern_with_ref_q(e).get() {
                    let map = std::mem::replace(&mut st.map, ExprMap::empty());
                    st.map = map.insert(p.snd().clone(), e.clone());
                }
            }
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                let (d, b) = (binder_type.clone(), body.clone());
                go(st, &d);
                go(st, &b);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                go(st, &t);
                go(st, &v);
                go(st, &b);
            }
            ExprView::App { r#fn, arg } => {
                let (g, a) = (r#fn.clone(), arg.clone());
                go(st, &g);
                go(st, &a);
            }
            ExprView::Mdata { expr, .. } => {
                let b = expr.clone();
                go(st, &b);
            }
            ExprView::Proj { r#struct, .. } => {
                let b = r#struct.clone();
                go(st, &b);
            }
            _ => {}
        }
    }
    let mut st = State {
        visited: vec![None; CACHE_SIZE],
        checked: std::collections::HashMap::new(),
        map: ExprMap::empty(),
    };
    go(&mut st, &e);
    st.map.into_obj()
}

/// `Array.getEvenElems`: the elements at even positions (a separated list without separators).
fn get_even_elems(xs: &LArray<Syntax>) -> Vec<Syntax> {
    xs.iter().step_by(2).cloned().collect()
}

/// `precheckMatch` (`@[builtin_quot_precheck Lean.Parser.Term.match]`): a `match` without
/// `generalizing`, motive or discriminant names, whose alternatives have one pattern list each:
/// the discriminants are prechecked, then each right-hand side with its pattern variables in scope
/// (stopping at the first alternative whose patterns cannot be read, such as antiquotations).
#[lean_obj::builtin_quot_precheck(
    "Lean.Parser.Term.match",
    decl = "Lean.Elab.Term.precheckMatch",
    lean_src = "Lean/Elab/Match.lean:185"
)]
#[lean_obj::lean_export("Lean.Elab.Term.precheckMatch", boxed)]
pub fn precheck_match(
    m: &mut lean_types::monad::PrecheckM<'_>,
    stx: Syntax,
) -> core::result::Result<(), Exception> {
    let unsupported = || Err(crate::elab::exception::unsupported_syntax_exception());
    if !is_of_kind(&stx, &name_of(&["Lean", "Parser", "Term", "match"])) {
        return unsupported();
    }
    if !is_node_of_null(&arg(&stx, 1), 0) || !is_node_of_null(&arg(&stx, 2), 0) {
        return unsupported();
    }
    let mut discrs: Vec<Syntax> = Vec::new();
    for d in get_even_elems(&get_args(&arg(&stx, 3))) {
        if !is_of_kind(&d, &name_of(&["Lean", "Parser", "Term", "matchDiscr"]))
            || !is_node_of_null(&arg(&d, 0), 0)
        {
            return unsupported();
        }
        discrs.push(arg(&d, 1));
    }
    let alts_stx = arg(&stx, 5);
    if !is_of_kind(
        &alts_stx,
        &name_of(&["Lean", "Parser", "Term", "matchAlts"]),
    ) {
        return unsupported();
    }
    let mut alts: Vec<(Vec<Syntax>, Syntax)> = Vec::new();
    for alt in get_args(&arg(&alts_stx, 0)).iter() {
        if !is_of_kind(alt, &name_of(&["Lean", "Parser", "Term", "matchAlt"])) {
            return unsupported();
        }
        let pats = arg(alt, 1);
        if !is_node_of_null(&pats, 1) {
            return unsupported();
        }
        alts.push((get_even_elems(&get_args(&arg(&pats, 0))), arg(alt, 3)));
    }
    for d in discrs {
        crate::elab::quotation::precheck::entries::precheck(m, d)?;
    }
    for (pats, rhs) in alts {
        let vars = match crate::elab_decl::pattern_var::get_patterns_vars(
            m.inner_mut(),
            &LArray::from_vec(pats),
        ) {
            Ok(v) => v,
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                return Ok(());
            }
        };
        let names = crate::elab_decl::pattern_var::get_pattern_var_names(vars);
        let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
            lean_types::monad::PrecheckFamily,
        >(0, move |m, _| {
            crate::elab::quotation::precheck::entries::precheck(m, rhs.clone())
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
        crate::elab::quotation::precheck::entry_with_new_locals(m, &names, k.into_obj())?;
    }
    Ok(())
}

/// `mkMatcher._redArg input`: `mkMatcher` with its unused term-level slots dropped (`MetaM`).
#[lean_obj::lean_export("Lean.Elab.Term.mkMatcher._redArg", via = "Lean.Meta.MetaM", boxed)]
pub fn mk_matcher_red_arg(m: &mut lean_types::monad::MetaM<'_>, input: Obj) -> Result<Obj> {
    use lean_obj::Value;
    let input = lean_types::lean::meta::r#match::r#match::MkMatcherInput::from_obj(input);
    crate::meta_match::match_::match_::exports::mk_matcher(m, input).map(Value::into_obj)
}

/// `withDepElimPatterns._redArg`: `withDepElimPatterns` without its erased result type.
#[lean_obj::lean_export(
    "Lean.Elab.Term.withDepElimPatterns._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn with_dep_elim_patterns_red_arg(
    m: &mut TermM<'_>,
    pattern_var_decls: Obj,
    ps: Obj,
    match_type: Obj,
    k: Obj,
) -> Result<Obj> {
    use lean_obj::Value;
    with_dep_elim_patterns(
        m,
        LArray::from_obj(pattern_var_decls),
        LArray::from_obj(ps),
        Expr::from_obj(match_type),
        k,
    )
}

/// `exprDependsOn e fvarId` at the `MetaM` under `TermElabM` (slean-meta's).
fn expr_depends_on_t(
    m: &mut TermM<'_>,
    e: Expr,
    fvar_id: lean_types::lean::expr::FVarId,
) -> Result<bool> {
    crate::meta::expr_def_eq::expr_depends_on(m.inner_mut(), &e, &fvar_id)
}

/// `localDeclDependsOn localDecl fvarId generalizeNondepLet`, on the state's metavariable context
/// (`crate::meta::depends_on`).
fn local_decl_depends_on_t(
    m: &mut TermM<'_>,
    decl: lean_types::lean::local_context::LocalDecl,
    fvar_id: lean_types::lean::expr::FVarId,
    generalize_nondep_let: bool,
) -> Result<bool> {
    Ok(crate::meta::depends_on::local_decl_depends_on(
        m.inner_mut(),
        &decl,
        &fvar_id,
        generalize_nondep_let,
    ))
}

/// `withExistingLocalDecls decls k` at `TermElabM`: `k` in the local context extended by `decls`
/// and their local instances (MetaM's withExistingLocalDecls, whose context `k` runs under).
fn with_existing_local_decls_t(
    m: &mut TermM<'_>,
    decls: LList<lean_types::lean::local_context::LocalDecl>,
    k: Obj,
) -> Result<Obj> {
    use crate::meta::basic::MetaOps;
    let ds: Vec<lean_types::lean::local_context::LocalDecl> = decls.iter().cloned().collect();
    let ctx = m
        .inner_mut()
        .with_existing_local_decls(&ds, |mm| Ok(mm.ctx().clone()))?;
    tem::with_meta_ctx(m, &ctx, |m| {
        lean_obj::closure::Closure::from_obj(k)
            .call(m, vec![])
            .map_err(Exception::from_obj)
    })
}

/// `mkIncorrectNumberOfPatternsMsg discrepancyKind expected actual pats` on pattern syntax
/// (Lean source: src/Lean/Meta/Match/Match.lean): "<kind> patterns in match alternative:
/// Expected <expected>, but found <actual>:" and the patterns, comma-separated and indented.
fn incorrect_number_of_patterns_msg(
    kind: &str,
    expected: &Nat,
    actual: usize,
    pats: &[Syntax],
) -> MessageData {
    let pats_msg = crate::data::vocab::message::message_join_sep(
        LList::from_vec(
            pats.iter()
                .map(|p| crate::data::vocab::message_format::of_syntax(p.clone()))
                .collect(),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(", ")),
    );
    crate::m!(
        kind,
        " patterns in match alternative: Expected ",
        expected.to_string(),
        ", but found ",
        actual.to_string(),
        ":",
        crate::data::vocab::message::indent_d(pats_msg)
    )
}
