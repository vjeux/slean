//! Helpers shared by the elab-decl track's ports in this crate (`Lean/Elab/MutualDef.lean`,
//! `LetRec.lean`, `DeclNameGen.lean`, `GuardMsgs.lean`, `Extra.lean`): errors and messages in a
//! monad at or above `MetaM`, and the `MetaM` binders whose compiled implementation only extends
//! the local context (their continuation then runs in Rust under the context they built).

use crate::core::rt::CoreOps;
use crate::core::rt::trace::TraceM;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

pub(crate) type R<T> = core::result::Result<T, Exception>;

/// A `String` as `MessageData` (`stringToMessageData`, what `m!` and `throwError` literals
/// become).
pub(crate) fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// A `String` literal coerced to `MessageData` (`ofFormat (Format.text s)`).
pub(crate) fn coerced_text(s: &str) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(s)))
}

/// `throwError msg` in a monad at or above `MetaM` (its `MonadError` instance:
/// `throw (.error (← getRef) (← addMessageContext msg))`).
pub(crate) fn throw_error<'a, M: TraceM<'a>, T>(m: &mut M, msg: MessageData) -> R<T> {
    let r = m.trace_core().ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt ref msg` (`withRef ref (throwError msg)`).
pub(crate) fn throw_error_at<'a, M: TraceM<'a>, T>(
    m: &mut M,
    r: &Syntax,
    msg: MessageData,
) -> R<T> {
    let r = slean_init::core_data::init::prelude::replace_ref(r, &m.trace_core().ref_());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// The Meta context and variable a compiled one-variable binder (`run`, given its continuation)
/// gives its continuation.
fn binder_ctx(
    m: &mut MetaM<'_>,
    run: impl FnOnce(&mut MetaM<'_>, Obj) -> R<Obj>,
) -> R<(MetaContext, Expr)> {
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<MetaFamily>(1, |mm, args| {
        let x = args.into_iter().next().expect("the binder's variable");
        Ok(Prod::new(mm.ctx().clone(), Expr::from_obj(x)).into_obj())
    });
    let r = run(m, k.into_obj())?;
    let p = Prod::<MetaContext, Expr>::from_obj(r);
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `withLocalDecl n bi type k kind`'s context and variable (`MetaM`).
pub(crate) fn local_decl_ctx(
    m: &mut MetaM<'_>,
    n: lean_types::init::prelude::Name,
    bi: u8,
    ty: Expr,
    kind: u8,
) -> R<(MetaContext, Expr)> {
    binder_ctx(m, |m, k| {
        crate::meta::scoped::exports::with_local_decl_imp(
            m,
            n,
            lean_types::lean::expr::BinderInfo::from_repr(bi),
            ty,
            k,
            lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
        )
    })
}

/// `whnf e` at transparency `.all` (`withTransparency .all`: the keyed config with its
/// transparency replaced, unless it already is `.all`).
pub(crate) fn whnf_all(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
    use lean_types::init::meta_types::TransparencyMode;
    use lean_types::lean::meta::basic::{ConfigApi, ContextApi as MetaContextApi};
    let ctx = m.ctx().clone();
    if crate::meta::basic_state::exports::context_config(&ctx).transparency()
        == TransparencyMode::All
    {
        return crate::meta::whnf::exports::whnf_imp(m, e);
    }
    let keyed = crate::meta::basic_state::exports::config_with_key_set_transparency(
        TransparencyMode::All,
        ctx.keyed_config().clone(),
    );
    let ctx = MetaContextApi::with_keyed_config(ctx, keyed);
    m.with_ctx(&ctx, move |m| crate::meta::whnf::exports::whnf_imp(m, e))
}

/// The Meta context, free variables and body a compiled telescope gives its continuation: `run`
/// calls the telescope with the continuation closure it is given.
fn telescope_ctx(
    m: &mut MetaM<'_>,
    run: impl FnOnce(&mut MetaM<'_>, Obj) -> R<Obj>,
) -> R<(MetaContext, lean_obj::LArray<Expr>, Expr)> {
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<MetaFamily>(2, |mm, args| {
        let mut it = args.into_iter();
        let xs = it.next().expect("a telescope's free variables");
        let body = it.next().expect("a telescope's body");
        let r = Prod::new(
            mm.ctx().clone(),
            Prod::new(lean_obj::LArray::<Expr>::from_obj(xs), Expr::from_obj(body)),
        );
        Ok(r.into_obj())
    });
    let r = run(m, k.into_obj())?;
    let p = Prod::<MetaContext, Prod<lean_obj::LArray<Expr>, Expr>>::from_obj(r);
    Ok((
        p.fst().clone(),
        p.snd().fst().clone(),
        p.snd().snd().clone(),
    ))
}

/// `forallBoundedTelescope type maxFVars? k cleanupAnnotations whnfType`'s context, variables
/// and body.
pub(crate) fn forall_bounded_telescope_ctx(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    cleanup: bool,
    whnf_type: bool,
) -> R<(MetaContext, lean_obj::LArray<Expr>, Expr)> {
    let max = match max_fvars {
        Some(n) => lean_types::Option::some(lean_obj::Nat::from_u64(n as u64)),
        None => lean_types::Option::none(),
    };
    telescope_ctx(m, |m, k| {
        crate::meta::scoped::exports::forall_bounded_telescope_imp(
            m, ty, max, k, cleanup, whnf_type,
        )
    })
}

/// `Term.withDeclName name x` (the compiled original: it also saves the parent declaration's info
/// context and sets the auxiliary-name prefix) with a Rust continuation.
pub(crate) fn with_decl_name<T: Value>(
    m: &mut lean_types::monad::TermM<'_>,
    name: lean_types::init::prelude::Name,
    x: impl Fn(&mut lean_types::monad::TermM<'_>) -> R<T> + 'static,
) -> R<T> {
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            x(m).map(|v| v.into_obj()).map_err(|e| e.into_obj())
        });
    let r = crate::elab::term::term_elab_m::with_decl_name(m, name, k.into_obj())?;
    Ok(T::from_obj(r))
}

/// `stx.getOptional?`: the one argument of a null node with one argument.
pub(crate) fn get_optional(stx: &Syntax) -> Option<Syntax> {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. }
            if lean_types::externs::init::prelude::name_beq(
                kind,
                &crate::elab::options::name_of(&["null"]),
            ) && args.len() == 1 =>
        {
            args.get(0).cloned()
        }
        _ => None,
    }
}

/// `stx[i]`.
pub(crate) fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::from_u64(i))
}

/// `stx.isOfKind k`.
pub(crate) fn is_of_kind(stx: &Syntax, k: &lean_types::init::prelude::Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

/// `stx.isNone`.
pub(crate) fn is_none(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            lean_types::externs::init::prelude::name_beq(
                kind,
                &crate::elab::options::name_of(&["null"]),
            ) && args.is_empty()
        }
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `withTheReader Core.Context f x` in `TermElabM`.
pub(crate) fn with_core_ctx_t<T>(
    m: &mut TermM<'_>,
    f: impl FnOnce(lean_types::lean::core_m::Context) -> lean_types::lean::core_m::Context,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    let ctx = f(m.inner().inner().ctx().clone());
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)), x)
}

/// `withReuseContext stx x`: `x` with `stx` as the reference, elaboration errors suppressed only
/// if they were and `stx` has missing parts.
pub(crate) fn with_reuse_context<T>(
    m: &mut TermM<'_>,
    stx: &Syntax,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let stx = stx.clone();
    with_core_ctx_t(
        m,
        move |ctx| {
            let suppress =
                ctx.suppress_elab_errors() && crate::data::vocab::syntax::has_missing(&stx);
            ctx.with_ref(stx).with_suppress_elab_errors(suppress)
        },
        x,
    )
}

/// `Attribute.marksDeprecated` (Lean v4.38 `Lean/Elab/Attributes.lean`): whether `attr` or any
/// transitively forwarded attribute is `@[deprecated]`.
pub(crate) fn attr_marks_deprecated(attr: &lean_types::lean::elab::attributes::Attribute) -> bool {
    use lean_types::lean::elab::attributes::AttributeApi as _;
    let deprecated = crate::elab::options::name_of(&["deprecated"]);
    lean_types::externs::init::prelude::name_beq(attr.name(), &deprecated)
        || attr.forwarded().iter().any(attr_marks_deprecated)
}

/// `withDeprecationContextFromAttrs attrs x`: `x` without deprecation checks when the attributes
/// include `deprecated` (directly or forwarded).
pub(crate) fn with_deprecation_context_from_attrs<T>(
    m: &mut TermM<'_>,
    attrs: &lean_obj::LArray<lean_types::lean::elab::attributes::Attribute>,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    if attrs.iter().any(attr_marks_deprecated) {
        crate::elab::term::term_elab_m::without_check_deprecated(m, x)
    } else {
        x(m)
    }
}

/// `modifyEnv f` in `MetaM` (and the monads over it): the core state's environment and cache, and
/// the meta cache reset too.
pub(crate) fn meta_modify_env(
    m: &mut MetaM<'_>,
    f: impl FnOnce(
        lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::environment::LeanEnvironment,
) {
    use crate::core::rt::CoreOps;
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    m.inner_mut().modify_env(f);
    let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.state().update(|s| s.with_cache(empty));
}

/// `withOptions f x` in `TermElabM` (`MonadWithOptions CoreM` lifted): `Core.withOptionsUnrestricted`
/// (options, their flags and `maxRecDepth`, the kernel's diagnostics switched to match), or the
/// violation report when the core context records its dependencies.
pub(crate) fn with_options_t<T>(
    m: &mut TermM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    use crate::core::rt::CoreOps;
    let recording =
        lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().inner().ctx());
    let f: Box<
        dyn FnOnce(
            lean_types::lean::data::options::Options,
        ) -> lean_types::lean::data::options::Options,
    > = if recording {
        Box::new(crate::env::globals::core_report_violation)
    } else {
        Box::new(f)
    };
    // the context `withOptionsUnrestricted` would run `x` in (its environment update happens now)
    let ctx = m
        .inner_mut()
        .inner_mut()
        .with_options_unrestricted(f, |core| core.ctx().clone());
    with_core_ctx_t(m, move |_| ctx, x)
}

/// The default `Term.Context` (`{}`, as `TermElabM.run'` takes it): every field at its default
/// (Lean/Elab/Term/TermElabM.lean, `structure Context`).
pub(crate) fn default_term_context() -> lean_types::lean::elab::term::term_elab_m::Context {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    lean_types::lean::elab::term::term_elab_m::Context::mk(
        lean_types::Option::none(),
        lean_types::List::nil(),
        true,
        true,
        lean_types::Option::none(),
        // `autoBoundImplicitForbidden := fun _ => false`
        lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)).into_obj(),
        TreeMap::<lean_types::init::prelude::Name, lean_types::init::prelude::Name>::empty()
            .into_obj(),
        TreeMap::<lean_types::init::prelude::Name, Expr>::empty().into_obj(),
        true,
        true,
        false,
        false,
        false,
        false,
        lean_types::Option::none(),
        true,
        false,
        lean_obj::LArray::new(),
    )
}

/// An `IO` error lifted into `TermElabM` (`MonadLift IO CoreM`): `.error ref (toString err)`.
pub(crate) fn io_err_t(
    m: &TermM<'_>,
    e: lean_types::init::system::io_error::Error,
) -> lean_types::lean::exception::Exception {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::ContextApi as _;
    let msg = crate::data::vocab::message::message_of_format(Format::text(
        slean_init::system::init::system::io_error::to_string(e),
    ));
    lean_types::lean::exception::Exception::error(m.inner().inner().ctx().r#ref().clone(), msg)
}

/// `forallTelescope type k cleanupAnnotations`'s context, variables and body (no reduction).
pub(crate) fn forall_telescope_ctx(
    m: &mut MetaM<'_>,
    ty: Expr,
    cleanup: bool,
) -> R<(MetaContext, lean_obj::LArray<Expr>, Expr)> {
    telescope_ctx(m, |m, k| {
        crate::meta::scoped::exports::forall_telescope_imp(m, ty, k, cleanup, false)
    })
}

/// `instantiateMVars e` in `MetaM`.
pub(crate) fn instantiate_mvars_meta(m: &mut MetaM<'_>, e: Expr) -> Expr {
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

/// `lambdaTelescope e k cleanupAnnotations`'s context, variables and body.
pub(crate) fn lambda_telescope_ctx(
    m: &mut MetaM<'_>,
    e: Expr,
    cleanup: bool,
) -> R<(MetaContext, lean_obj::LArray<Expr>, Expr)> {
    lambda_bounded_telescope_ctx(m, e, None, cleanup)
}

/// `lambdaBoundedTelescope e maxFVars k cleanupAnnotations`'s context, variables and body (all
/// leading lambdas without a bound).
pub(crate) fn lambda_bounded_telescope_ctx(
    m: &mut MetaM<'_>,
    e: Expr,
    max_fvars: Option<usize>,
    cleanup: bool,
) -> R<(MetaContext, lean_obj::LArray<Expr>, Expr)> {
    let max = match max_fvars {
        Some(n) => lean_types::Option::some(lean_obj::Nat::from_u64(n as u64)),
        None => lean_types::Option::none(),
    };
    telescope_ctx(m, |m, k| {
        crate::meta::scoped::exports::lambda_telescope_imp(
            m, e, true, false, true, false, &max, k, cleanup,
        )
    })
}

/// `Closure::from_fn` over a function whose captures are `Send + Sync` (Lean values only as
/// `lean_obj::Shared`, marked multi-threaded): a Lean closure can cross threads, and
/// `lean_mark_mt` cannot see what a Rust closure captures (spec 003 FR13, the bound lean-obj's
/// `from_fn` is getting).
pub(crate) fn closure_fn(
    arity: usize,
    f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static,
) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn(arity, f)
}

/// `Closure::from_monadic_fn` over a function whose captures are `Send + Sync`, as
/// [`closure_fn`].
pub(crate) fn closure_monadic_fn<M: lean_obj::closure::MonadFamily>(
    arity: usize,
    f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_monadic_fn::<M>(arity, f)
}

/// `e.find? p` (Lean/Util/FindExpr.lean: `Expr.findImpl?`, C++ `find` over `for_each_fn<true>`)
/// for a native predicate: the first subterm satisfying `p` in that traversal's pre-order (an
/// application's function part, partial applications included, before its argument; a shared
/// subterm visited once), without the Lean closure call per subterm that `find?` through a
/// closure makes (about 2% of lean-bench core/Simp in the predefinition checks).
pub(crate) fn expr_find(e: &Expr, mut p: impl FnMut(&Expr) -> bool) -> Option<Expr> {
    use lean_types::lean::expr::ExprView;
    fn go(
        e: &Expr,
        p: &mut impl FnMut(&Expr) -> bool,
        seen: &mut slean_leanobj::fx::FxHashSet<usize>,
    ) -> Option<Expr> {
        let view = e.view();
        if let ExprView::Const { .. } | ExprView::Bvar { .. } | ExprView::Sort { .. } = view {
            return p(e).then(|| e.clone());
        }
        // C++ `visited`: only subterms that may be shared are remembered.
        if !e.as_obj().is_exclusive() && !seen.insert(e.as_obj().addr()) {
            return None;
        }
        if p(e) {
            return Some(e.clone());
        }
        match view {
            ExprView::Mdata { expr, .. } => go(expr, p, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, p, seen),
            ExprView::App { r#fn, arg } => go(r#fn, p, seen).or_else(|| go(arg, p, seen)),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => go(binder_type, p, seen).or_else(|| go(body, p, seen)),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r#type, p, seen)
                .or_else(|| go(value, p, seen))
                .or_else(|| go(body, p, seen)),
            _ => None,
        }
    }
    let mut seen = slean_leanobj::fx::FxHashSet::default();
    go(e, &mut p, &mut seen)
}
