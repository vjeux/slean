//! The `TermElabM` instance dictionaries the docstring elaborator passes to monad-generic
//! declarations (their Rust ports, or compiled code), in place of the compiled specializations
//! of those declarations at `TermElabM` (aux calls). Each method is a Rust closure over the
//! term handle and reads or updates what the instance `TermElabM` lifts from `CoreM` and `MetaM`
//! reads or updates (Lean/CoreM.lean, Lean/Meta/Basic.lean).
#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::monad::{TermFamily, TermM};

type R<T> = Result<T, Exception>;

/// A `TermElabM` action of `arity` own arguments.
fn action(arity: usize, f: fn(&mut TermM<'_>, Vec<Obj>) -> R<Obj>) -> Obj {
    Closure::from_monadic_fn::<TermFamily>(arity, move |t, args| {
        f(t, args).map_err(Value::into_obj)
    })
    .into_obj()
}

/// `Monad TermElabM`.
pub fn monad() -> lean_types::init::prelude::Monad<Obj> {
    lean_calls::lean::elab::term::term_elab_m::INST_MONAD_TERM_ELAB_M
        .get()
        .clone()
}

/// `MonadResolveName TermElabM`: `CoreM`'s current namespace and open declarations.
pub fn resolve_name() -> lean_types::lean::resolve_name::MonadResolveName<Obj> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::resolve_name::MonadResolveNameApi as _;
    lean_types::lean::resolve_name::MonadResolveName::mk(
        action(0, |t, _| {
            Ok(t.inner()
                .inner()
                .ctx()
                .to_cold()
                .curr_namespace()
                .clone()
                .into_obj())
        }),
        action(0, |t, _| {
            Ok(t.inner()
                .inner()
                .ctx()
                .to_cold()
                .open_decls()
                .clone()
                .into_obj())
        }),
    )
}

/// `MonadEnv TermElabM`: `MetaM`'s (the environment in `Core.State`; `modifyEnv` resets the
/// caches).
pub fn env() -> lean_types::lean::environment::MonadEnv<Obj> {
    use lean_types::lean::environment::MonadEnvApi as _;
    use slean_core::rt::core_m::CoreOps as _;
    lean_types::lean::environment::MonadEnv::mk(
        action(0, |t, _| Ok(t.inner().inner().env().clone().into_obj())),
        action(1, |t, args| {
            let f = Closure::from_obj(args[0].clone());
            slean_meta::imports::meta_modify_env(t.inner_mut(), |env| {
                lean_types::lean::environment::LeanEnvironment::from_obj(f.apply1(env.into_obj()))
            });
            Ok(Obj::boxed(0))
        }),
    )
}

/// `MonadOptions TermElabM`: `CoreM`'s (`getOptions` checked inside a computation recording its
/// dependencies, `getOptionsUnrestricted` not).
pub fn options() -> lean_types::lean::data::options::MonadOptions<Obj> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::data::options::MonadOptionsApi as _;
    lean_types::lean::data::options::MonadOptions::mk(
        action(0, |t, _| {
            Ok(lean_calls::lean::core_m::checked_options(t.inner().inner().ctx()).into_obj())
        }),
        action(0, |t, _| {
            Ok(t.inner()
                .inner()
                .ctx()
                .to_cold()
                .options()
                .clone()
                .into_obj())
        }),
    )
}

/// `MonadLog TermElabM`: `CoreM`'s (the reference, file map and name; errors in the message
/// log; `logMessage` as `log_at`'s).
pub fn log() -> lean_types::lean::log::MonadLog<Obj> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::log::MonadLogApi as _;
    let file_map: Obj = action(0, |t, _| {
        Ok(t.inner()
            .inner()
            .ctx()
            .to_cold()
            .file_map()
            .clone()
            .into_obj())
    });
    lean_types::lean::log::MonadLog::mk(
        lean_types::lean::data::position::MonadFileMap::from_obj(file_map),
        action(0, |t, _| {
            Ok(t.inner().inner().ctx().r#ref().clone().into_obj())
        }),
        action(0, |t, _| {
            Ok(t.inner()
                .inner()
                .ctx()
                .to_cold()
                .file_name()
                .clone()
                .into_obj())
        }),
        action(0, |t, _| {
            let msgs = t.inner().inner().with_state(|s| s.messages().clone());
            Ok(Obj::boxed(
                lean_calls::lean::message::has_errors(&msgs) as usize
            ))
        }),
        action(1, |t, args| {
            let msg = lean_types::lean::message::BaseMessage::from_obj(args[0].clone());
            slean_core::rt::log::core_log_message(t.inner_mut().inner_mut(), msg);
            Ok(Obj::boxed(0))
        }),
    )
}

/// `AddMessageContext TermElabM`: `MetaM`'s `addMessageContextFull`.
pub fn add_message_context() -> lean_types::lean::message::AddMessageContext<Obj> {
    use lean_types::lean::message::AddMessageContextApi as _;
    use slean_core::rt::trace::TraceM as _;
    lean_types::lean::message::AddMessageContext::mk(action(1, |t, args| {
        let msg = lean_types::lean::message::MessageData::from_obj(args[0].clone());
        t.inner_mut().add_message_context(msg).map(Value::into_obj)
    }))
}

/// `MonadLCtx TermElabM`: `MetaM`'s local context.
pub fn lctx() -> lean_types::lean::local_context::MonadLCtx<Obj> {
    use lean_types::lean::meta::basic::ContextApi as _;
    lean_types::lean::local_context::MonadLCtx::from_obj(action(0, |t, _| {
        Ok(t.inner().ctx().lctx().clone().into_obj())
    }))
}

/// Runs a `TermElabM` action (a closure of the monad's context and the world) on the handle.
pub fn run(t: &mut TermM<'_>, action: Obj) -> R<Obj> {
    Closure::from_obj(action)
        .call(t, vec![])
        .map_err(Exception::from_obj)
}

/// `unresolveNameGlobalAvoidingLocals n fullNames` at `TermElabM` (the generic declaration over
/// these dictionaries).
pub fn unresolve_name_global_avoiding_locals(
    t: &mut TermM<'_>,
    n: lean_types::init::prelude::Name,
    full_names: bool,
) -> R<lean_types::init::prelude::Name> {
    let a = lean_calls::lean::resolve_name::unresolve_name_global_avoiding_locals::<Obj>(
        monad(),
        resolve_name(),
        env(),
        options(),
        log(),
        add_message_context(),
        lctx(),
        n,
        full_names,
    );
    run(t, a).map(lean_types::init::prelude::Name::from_obj)
}

/// `resolveLocalName n` at `TermElabM` (the generic declaration over these dictionaries): the
/// local the name refers to, with the projections that follow it, if any.
pub fn resolve_local_name(
    t: &mut TermM<'_>,
    n: lean_types::init::prelude::Name,
) -> R<
    lean_types::Option<
        lean_types::Prod<lean_types::lean::expr::Expr, lean_types::List<lean_obj::LString>>,
    >,
> {
    let a = lean_calls::lean::resolve_name::resolve_local_name::<Obj>(
        monad(),
        resolve_name(),
        env(),
        options(),
        log(),
        add_message_context(),
        lctx(),
        n,
    );
    run(t, a).map(lean_types::Option::from_obj)
}

/// `MonadError TermElabM`: [`except_of`], [`monad_ref`] and [`add_error_message_context`].
pub fn error() -> lean_types::lean::exception::MonadError<Obj> {
    use lean_types::lean::exception::MonadErrorApi as _;
    lean_types::lean::exception::MonadError::mk(
        except_of(),
        monad_ref(),
        add_error_message_context(),
    )
}

/// `MonadExceptOf Exception TermElabM`: exceptions thrown and caught as `EIO` does (`throw`,
/// `tryCatch` with no state rollback).
pub fn except_of() -> lean_types::init::prelude::MonadExceptOf<Obj> {
    use lean_types::init::prelude::MonadExceptOfApi as _;
    lean_types::init::prelude::MonadExceptOf::mk(
        // `throw {α} e`.
        action(2, |_, args| Err(Exception::from_obj(args[1].clone()))),
        // `tryCatch {α} x h`.
        action(3, |t, args| {
            match Closure::cast_ref(&args[1]).call(t, vec![]) {
                Ok(v) => Ok(v),
                Err(e) => {
                    let handler = Closure::cast_ref(&args[2]).apply1(e);
                    Closure::from_obj(handler)
                        .call(t, vec![])
                        .map_err(Exception::from_obj)
                }
            }
        }),
    )
}

/// `MonadRef TermElabM`: `CoreM`'s reference (`withRef` through `replaceRef`).
pub fn monad_ref() -> lean_types::init::prelude::MonadRef<Obj> {
    use lean_types::init::prelude::MonadRefApi as _;
    lean_types::init::prelude::MonadRef::mk(
        action(0, |t, _| {
            use lean_types::lean::core_m::ContextApi as _;
            Ok(t.inner().inner().ctx().r#ref().clone().into_obj())
        }),
        // `withRef {α} ref x`.
        action(3, |t, args| {
            let r = lean_types::init::prelude::Syntax::from_obj(args[1].clone());
            let x = args[2].clone();
            crate::term::term_elab_m::with_ref(t, &r, |t| {
                Closure::cast_ref(&x)
                    .call(t, vec![])
                    .map_err(Exception::from_obj)
            })
        }),
    )
}

/// `AddErrorMessageContext TermElabM`.
pub fn add_error_message_context() -> lean_types::lean::exception::AddErrorMessageContext<Obj> {
    lean_calls::lean::elab::term::term_elab_m::INST_ADD_ERROR_MESSAGE_CONTEXT_TERM_ELAB_M
        .get()
        .clone()
}

/// `resolveGlobalConstNoOverload id` at `TermElabM` (the generic declaration over these
/// dictionaries).
pub fn resolve_global_const_no_overload(
    t: &mut TermM<'_>,
    id: lean_types::init::prelude::Syntax,
) -> R<lean_types::init::prelude::Name> {
    let a = lean_calls::lean::resolve_name::resolve_global_const_no_overload::<Obj>(
        monad(),
        resolve_name(),
        env(),
        options(),
        log(),
        add_message_context(),
        error(),
        id,
    );
    run(t, a).map(lean_types::init::prelude::Name::from_obj)
}

/// `resolveNamespace id` at `TermElabM` (the generic declaration over these dictionaries).
pub fn resolve_namespace(
    t: &mut TermM<'_>,
    id: lean_types::init::prelude::TSyntax,
) -> R<lean_types::List<lean_types::init::prelude::Name>> {
    let a = lean_calls::lean::resolve_name::lean_resolve_namespace::<Obj>(
        monad(),
        resolve_name(),
        env(),
        error(),
        id,
    );
    run(t, a).map(lean_types::List::from_obj)
}

/// `OpenDecl.resolveNameUsingNamespacesCore nss idStx` at `TermElabM` (the generic declaration
/// over these dictionaries).
pub fn resolve_name_using_namespaces_core(
    t: &mut TermM<'_>,
    nss: lean_types::List<lean_types::init::prelude::Name>,
    id_stx: lean_types::init::prelude::Syntax,
) -> R<lean_types::init::prelude::Name> {
    let a = lean_calls::lean::elab::open::resolve_name_using_namespaces_core::<Obj>(
        monad(),
        env(),
        except_of(),
        monad_ref(),
        add_error_message_context(),
        add_message_context(),
        log(),
        options(),
        resolve_name(),
        nss,
        id_stx,
    );
    run(t, a).map(lean_types::init::prelude::Name::from_obj)
}

/// `MonadTrace TermElabM`: `CoreM`'s trace state (in `Core.State`) and its cached inherited trace
/// options (in `Core.Context`).
pub fn trace() -> lean_types::lean::util::trace::MonadTrace<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::util::trace::MonadTraceApi as _;
    lean_types::lean::util::trace::MonadTrace::mk(
        action(1, |t, args| {
            let f = Closure::from_obj(args[0].clone());
            t.inner_mut().inner_mut().state().update(|s| {
                let ts = lean_types::lean::util::trace::TraceState::from_obj(
                    f.apply1(s.trace_state().clone().into_obj()),
                );
                s.with_trace_state(ts)
            });
            Ok(Obj::boxed(0))
        }),
        action(0, |t, _| {
            Ok(t.inner()
                .inner()
                .with_state(|s| s.trace_state().clone())
                .into_obj())
        }),
        action(0, |t, _| {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            Ok(t.inner()
                .inner()
                .ctx()
                .to_cold()
                .inherited_trace_options()
                .clone()
                .into_obj())
        }),
    )
}

/// `recordExtraModUseFromDecl declName isMeta` at `TermElabM` (the generic declaration over these
/// dictionaries).
pub fn record_extra_mod_use_from_decl(
    t: &mut TermM<'_>,
    decl_name: lean_types::init::prelude::Name,
    is_meta: bool,
) -> R<()> {
    let a = lean_calls::lean::extra_mod_uses::record_extra_mod_use_from_decl::<Obj>(
        monad(),
        env(),
        trace(),
        options(),
        monad_ref(),
        add_message_context(),
        decl_name,
        is_meta,
    );
    run(t, a).map(drop)
}

/// `Linter.logLintIf linterOption stx msg` at `TermElabM` (the generic declaration over these
/// dictionaries).
pub fn log_lint_if(
    t: &mut TermM<'_>,
    linter_option: lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
) -> R<()> {
    let a = lean_calls::lean::linter::init::log_lint_if::<Obj>(
        monad(),
        log(),
        add_message_context(),
        options(),
        env(),
        linter_option,
        stx,
        msg,
    );
    run(t, a).map(drop)
}

/// `MonadMCtx TermElabM`: `MetaM`'s metavariable context (in `Meta.State`).
pub fn mctx() -> lean_types::lean::metavar_context::MonadMCtx<Obj> {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::MonadMCtxApi as _;
    lean_types::lean::metavar_context::MonadMCtx::mk(
        action(0, |t, _| {
            Ok(t.inner().with_state(|s| s.mctx().clone()).into_obj())
        }),
        action(1, |t, args| {
            let f = Closure::from_obj(args[0].clone());
            t.inner_mut().state().update(|s| {
                let m = lean_types::lean::metavar_context::MetavarContext::from_obj(
                    f.apply1(s.mctx().clone().into_obj()),
                );
                s.with_mctx(m)
            });
            Ok(Obj::boxed(0))
        }),
    )
}

/// `MetavarContext.isWellFormed lctx e` at `TermElabM` (the generic declaration over these
/// dictionaries).
pub fn is_well_formed(
    t: &mut TermM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    e: lean_types::lean::expr::Expr,
) -> R<bool> {
    let a = lean_calls::lean::metavar_context::is_well_formed::<Obj>(monad(), mctx(), lctx, e);
    run(t, a).map(|b| b.unbox() == Some(1))
}

/// `TermElabM`'s `AddErrorMessageContext.add ref msg` (`getBetterRef` from the macro stack,
/// `addMessageContextFull`, `addMacroStack`): the compiled instance, a declaration.
pub fn term_add_error_context(
    t: &mut TermM<'_>,
    r: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
) -> R<(
    lean_types::init::prelude::Syntax,
    lean_types::lean::message::MessageData,
)> {
    use lean_types::ProdApi as _;
    let inst = add_error_message_context();
    let p = Closure::cast_ref(inst.as_obj())
        .call(t, vec![r.into_obj(), msg.into_obj()])
        .map_err(Exception::from_obj)?;
    let p = lean_types::Prod::<
        lean_types::init::prelude::Syntax,
        lean_types::lean::message::MessageData,
    >::from_obj(p);
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `throwUnknownConstantAt ref constName` at `TermElabM`: `withRef ref` around runtime's
/// `throwUnknownConstant` (`slean_core::rt::monad_env`) with `TermElabM`'s error context.
pub fn throw_unknown_constant_at<T>(
    t: &mut TermM<'_>,
    r: lean_types::init::prelude::Syntax,
    n: lean_types::init::prelude::Name,
) -> R<T> {
    crate::term::term_elab_m::with_ref(t, &r, |t| {
        slean_core::rt::monad_env::throw_unknown_constant_with(t, n, &mut term_add_error_context)
    })
}

/// `getConstInfo constName` at `TermElabM`: runtime's (`slean_core::rt::monad_env`) with
/// `TermElabM`'s error context.
pub fn get_const_info(
    t: &mut TermM<'_>,
    n: lean_types::init::prelude::Name,
) -> R<lean_types::lean::declaration::ConstantInfo> {
    slean_core::rt::monad_env::get_const_info_with(t, n, &mut term_add_error_context)
}
