//! Helpers shared by the elab-decl track's ports in this crate (`Lean/Elab/MutualDef.lean`,
//! `LetRec.lean`, `DeclNameGen.lean`, `GuardMsgs.lean`, `Extra.lean`): errors and messages in a
//! monad at or above `MetaM`, and the `MetaM` binders whose compiled implementation only extends
//! the local context (their continuation then runs in Rust under the context they built).

pub(crate) use crate::core::rt::defaults::term_context as default_term_context;
pub(crate) use crate::core::rt::message::cat;
pub(crate) use crate::core::rt::monad_env::{throw_error, throw_error_at};
pub(crate) use crate::data::data::lsp::closure_fn;
pub(crate) use crate::elab::quot::is_of_kind;
use crate::elab_decl::term::telescope_ctx;
pub(crate) use crate::elab_decl::term::{
    forall_bounded_telescope_ctx, forall_telescope_ctx,
    instantiate_mvars as instantiate_mvars_meta, local_decl_ctx, meta_modify_env,
    with_options as with_options_t,
};
pub(crate) use crate::elab_decl::util::{is_none, text};
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::monad::{CommandM, MetaM, TermM};
use lean_types::prelude::*;

pub(crate) type R<T> = core::result::Result<T, Exception>;

/// A `String` literal coerced to `MessageData` (`ofFormat (Format.text s)`).
pub(crate) fn coerced_text(s: &str) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::of_format(Format::text(LString::new(s)))
}

/// `Format.line` as `MessageData`.
pub(crate) fn of_format_line() -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::of_format(Format::line())
}

/// `throwUnsupportedSyntax`.
pub(crate) fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `liftIO`: an I/O error becomes an error at the command's reference.
pub(crate) fn lift_io<T>(m: &CommandM<'_>, r: Result<T, IoError>) -> R<T> {
    use lean_types::lean::elab::command::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    r.map_err(|e| {
        // `↑(toString e) : MessageData` is `ofFormat (format _)`
        let msg = {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            crate::data::vocab::message::of_format(Format::text(
                slean_init::system::init::system::io_error::to_string(e),
            ))
        };
        Exception::error(m.ctx().r#ref().clone(), msg)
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
        return crate::meta::whnf::whnf_imp(m, e);
    }
    let keyed = crate::meta::basic_state::config_with_key_set_transparency(
        TransparencyMode::All,
        &ctx.keyed_config(),
    );
    let ctx = MetaContextApi::with_keyed_config(ctx, keyed);
    m.with_ctx(&ctx, move |m| crate::meta::whnf::whnf_imp(m, e))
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
            if *kind == crate::elab::options::name_of(&["null"]) && args.len() == 1 =>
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
pub(crate) fn kind_is(stx: &Syntax, k: &[&str]) -> bool {
    let kind = crate::elab::options::name_of(k);
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &kind)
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

/// `withDeprecationContextFromAttrs attrs x`: `x` without deprecation checks when the attributes
/// include `deprecated`.
pub(crate) fn with_deprecation_context_from_attrs<T>(
    m: &mut TermM<'_>,
    attrs: &lean_obj::LArray<lean_types::lean::elab::attributes::Attribute>,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    use lean_types::lean::elab::attributes::AttributeApi;
    let deprecated = crate::elab::options::name_of(&["deprecated"]);
    if attrs.iter().any(|a| *a.name() == deprecated) {
        crate::elab::term::term_elab_m::without_check_deprecated(m, x)
    } else {
        x(m)
    }
}

/// An `IO` error lifted into `TermElabM` (`MonadLift IO CoreM`): `.error ref (toString err)`.
pub(crate) fn io_err_t(
    m: &TermM<'_>,
    e: lean_types::init::system::io_error::Error,
) -> lean_types::lean::exception::Exception {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::ContextApi as _;
    let msg = crate::data::vocab::message::of_format(Format::text(
        slean_init::system::init::system::io_error::to_string(e),
    ));
    lean_types::lean::exception::Exception::error(m.inner().inner().ctx().r#ref().clone(), msg)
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

/// `Closure::from_monadic_fn` over a function whose captures are `Send + Sync`, as
/// [`closure_fn`].
pub(crate) fn closure_monadic_fn<M: lean_obj::closure::MonadFamily>(
    arity: usize,
    f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_monadic_fn::<M>(arity, f)
}
