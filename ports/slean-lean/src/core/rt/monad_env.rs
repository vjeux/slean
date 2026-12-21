//! Port of Lean v4.37.0's `getConstInfo`/`getAsyncConstInfo` (`src/Lean/MonadEnv.lean`) and the
//! unknown-constant error they throw (`throwUnknownConstant`, `mkUnknownIdentifierMessage`,
//! `src/Lean/Exception.lean`; Copyright Microsoft Corporation, Apache 2.0), generic over every
//! monad lifting `MonadEnv` from `CoreM` ([`TraceM`]): one Rust implementation for the ports that
//! call compiled specializations of them.
//!
//! `throwError`'s `AddErrorMessageContext.add` is the monad's `addMessageContext` here, as in
//! `CoreM`, `MetaM` and the layers between; a monad whose instance adds more (`TermElabM` and
//! `CommandElabM` add the macro stack) passes its own through the `_with` forms.

use super::core_m::CoreResult;
use super::trace::TraceM;
use lean_obj::LString;
use lean_types::init::prelude::NameApi as _;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ContextApi, StateApi};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::{
    AsyncConstantInfo, EnvironmentHeaderApi, LeanEnvironment, LeanEnvironmentApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi as _, MessageDataContext};
use lean_types::prelude::*;

/// `AddErrorMessageContext.add ref msg` of a monad: `(ref, ← addMessageContext msg)` by default.
pub type AddErrorContext<'f, H> =
    &'f mut dyn FnMut(&mut H, Syntax, MessageData) -> CoreResult<(Syntax, MessageData)>;

/// `AddErrorMessageContext.add ref msg` of `CoreM`, `MetaM` and the layers between:
/// `(ref, ← addMessageContext msg)`.
pub fn default_add<'a, H: TraceM<'a>>(
    h: &mut H,
    r: Syntax,
    msg: MessageData,
) -> CoreResult<(Syntax, MessageData)> {
    Ok((r, h.add_message_context(msg)?))
}

fn env_of<'a, H: TraceM<'a>>(h: &H) -> LeanEnvironment {
    h.trace_core().with_state(|s| s.env().clone())
}

fn str_msg(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// `mkUnknownIdentifierMessageCore msg declHint`: `msg` with a note when `declHint` is a
/// declaration hidden by the exporting view (private, or imported privately). Pure over the
/// environment (its only effect is `getEnv`).
pub fn mk_unknown_identifier_message_core(
    env: &LeanEnvironment,
    msg: MessageData,
    hint: &Name,
) -> MessageData {
    if *hint == Name::anonymous() || !env.is_exporting() {
        return msg;
    }
    let private_env = crate::env::environment::set_exporting(env.clone(), false);
    if !crate::env::environment::contains(private_env.clone(), hint.clone(), false) {
        return msg;
    }
    // `.withContext { env := env.setExporting false, opts := {}, mctx := {}, lctx := {} } <|
    // .ofConstName declHint`
    let c = MessageData::with_context(
        MessageDataContext::mk(
            private_env.clone(),
            super::imports::metavar_context_default(),
            super::imports::local_context_empty(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
        ),
        crate::data::vocab::message_format::of_const_name_port(hint.clone(), false),
    );
    let comp = MessageData::compose;
    // Asked of the private view: the public view's imported constants lack the private ones.
    let note = match crate::env::environment::get_module_idx_for_q(&private_env, hint).get() {
        None => comp(
            comp(str_msg("A private declaration `"), c),
            str_msg(
                "` (from the current module) exists but would need to be public to access here.",
            ),
        ),
        Some(idx) => {
            let header = crate::env::environment::header(env);
            let i = idx.to_u64().map_or(usize::MAX, |i| i as usize);
            // `env.header.moduleNames[idx]!`
            let m = lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
                .get(i)
                .cloned()
                .unwrap_or_else(lean_types::init::prelude::Name::anonymous);
            let mod_msg = crate::data::vocab::message::message_of_name(m);
            let mod_exported =
                lean_types::lean::environment::EnvironmentHeaderApi::modules(&header)
                    .get(i)
                    .is_some_and(|im| {
                        use lean_types::lean::environment::EffectiveImportApi as _;
                        use lean_types::lean::setup::ImportApi as _;
                        im.to_import().is_exported()
                    });
            if crate::core::private_name::is_private_name(hint) {
                comp(
                    comp(
                        comp(
                            comp(str_msg("A private declaration `"), c),
                            str_msg("` (from `"),
                        ),
                        mod_msg,
                    ),
                    str_msg("`) exists but would need to be public to access here."),
                )
            } else if mod_exported {
                comp(
                    comp(
                        comp(
                            comp(
                                comp(
                                    comp(str_msg("A declaration `"), c),
                                    str_msg("` exists in the private scope of `"),
                                ),
                                mod_msg.clone(),
                            ),
                            str_msg("`, which is accessible here through `import all`, but `"),
                        ),
                        mod_msg,
                    ),
                    str_msg("` does not export it, so it cannot be accessed in a public scope."),
                )
            } else {
                comp(
                    comp(
                        comp(
                            comp(str_msg("A public declaration `"), c),
                            str_msg(
                                "` exists but is imported privately; consider adding `public import ",
                            ),
                        ),
                        mod_msg,
                    ),
                    str_msg("`."),
                )
            }
        }
    };
    comp(msg, crate::data::vocab::message::message_note(note))
}

/// `mkUnknownIdentifierMessage msg declHint` at the environment `env`: the core message, tagged
/// as an unknown identifier (`unknownIdentifierMessageTag`).
pub fn mk_unknown_identifier_message(
    env: &LeanEnvironment,
    msg: MessageData,
    hint: &Name,
) -> MessageData {
    MessageData::tagged(
        crate::lean_globals::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
            .get()
            .clone(),
        mk_unknown_identifier_message_core(env, msg, hint),
    )
}

/// `throwUnknownConstant constName`, `AddErrorMessageContext.add` given: `Unknown constant
/// `{.ofConstName constName}``, tagged as an unknown identifier, at the current reference.
pub fn throw_unknown_constant_with<'a, H: TraceM<'a>, T>(
    h: &mut H,
    n: Name,
    add: AddErrorContext<'_, H>,
) -> CoreResult<T> {
    // `throwUnknownConstantAt (← getRef)`: `replaceRef ref ref` is `ref`
    let r = h.trace_core().ctx().r#ref().clone();
    throw_unknown_constant_at_with(h, &r, n, add)
}

/// `throwUnknownConstantAt ref constName`, `AddErrorMessageContext.add` given: the unknown-constant
/// error at `replaceRef ref (← getRef)`.
pub fn throw_unknown_constant_at_with<'a, H: TraceM<'a>, T>(
    h: &mut H,
    r: &Syntax,
    n: Name,
    add: AddErrorContext<'_, H>,
) -> CoreResult<T> {
    let r = slean_init::core_data::init::prelude::replace_ref(r, h.trace_core().ctx().r#ref());
    let msg = MessageData::compose(
        MessageData::compose(
            str_msg("Unknown constant `"),
            crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
        ),
        str_msg("`"),
    );
    let msg = mk_unknown_identifier_message(&env_of(h), msg, &n);
    let (r, msg) = add(h, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwUnknownConstant constName`.
pub fn throw_unknown_constant<'a, H: TraceM<'a>, T>(h: &mut H, n: Name) -> CoreResult<T> {
    throw_unknown_constant_with(h, n, &mut default_add)
}

/// `getConstInfo constName`, `AddErrorMessageContext.add` given.
pub fn get_const_info_with<'a, H: TraceM<'a>>(
    h: &mut H,
    n: Name,
    add: AddErrorContext<'_, H>,
) -> CoreResult<ConstantInfo> {
    match crate::env::environment::find_q(env_of(h), n.clone(), false)
        .get()
        .cloned()
    {
        Some(c) => Ok(c),
        None => throw_unknown_constant_with(h, n, add),
    }
}

/// `getConstInfo constName`: the constant, else the unknown-constant error.
pub fn get_const_info<'a, H: TraceM<'a>>(h: &mut H, n: Name) -> CoreResult<ConstantInfo> {
    get_const_info_with(h, n, &mut default_add)
}

/// `getConstVal constName` (src/Lean/MonadEnv.lean): the constant's `ConstantVal` from
/// `Environment.findConstVal?` (no wait on an asynchronous constant's value), else the
/// unknown-constant error.
pub fn get_const_val<'a, H: TraceM<'a>>(
    h: &mut H,
    n: Name,
) -> CoreResult<lean_types::lean::declaration::ConstantVal> {
    match crate::env::environment::find_const_val_q(env_of(h), n.clone(), false)
        .get()
        .cloned()
    {
        Some(c) => Ok(c),
        None => throw_unknown_constant_with(h, n, &mut default_add),
    }
}

/// `getAsyncConstInfo constName skipRealize`, `AddErrorMessageContext.add` given.
pub fn get_async_const_info_with<'a, H: TraceM<'a>>(
    h: &mut H,
    n: Name,
    skip_realize: bool,
    add: AddErrorContext<'_, H>,
) -> CoreResult<AsyncConstantInfo> {
    match crate::env::environment::find_async_q(env_of(h), n.clone(), skip_realize)
        .get()
        .cloned()
    {
        Some(c) => Ok(c),
        None => throw_unknown_constant_with(h, n, add),
    }
}

/// `getAsyncConstInfo constName skipRealize`: the constant's async info, else the
/// unknown-constant error.
pub fn get_async_const_info<'a, H: TraceM<'a>>(
    h: &mut H,
    n: Name,
    skip_realize: bool,
) -> CoreResult<AsyncConstantInfo> {
    get_async_const_info_with(h, n, skip_realize, &mut default_add)
}

/// `ResolveName.backward.privateInPublic` and its `.warn`, read with their defaults.
fn private_in_public_option(
    o: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    opts: &lean_types::lean::data::options::Options,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    crate::data::data::options::option_get_bool(opts.clone(), o.name().clone(), o.def_value().get())
}

/// `checkPrivateInPublic id` (`src/Lean/ResolveName.lean`): a warning when `id` is a private
/// name accessed from the exporting view, which only `backward.privateInPublic` allows (unless its
/// `.warn` is off).
pub fn check_private_in_public<'a, H: TraceM<'a>>(h: &mut H, id: &Name) -> CoreResult<()> {
    check_private_in_public_core(h, None, id)
}

/// `checkPrivateInPublic id` under `withRef ref`: its warning logged at `ref`.
pub fn check_private_in_public_at<'a, H: TraceM<'a>>(
    h: &mut H,
    r: &Syntax,
    id: &Name,
) -> CoreResult<()> {
    check_private_in_public_core(h, Some(r), id)
}

fn check_private_in_public_core<'a, H: TraceM<'a>>(
    h: &mut H,
    r: Option<&Syntax>,
    id: &Name,
) -> CoreResult<()> {
    let env = env_of(h);
    if !env.is_exporting() || !crate::core::private_name::is_private_name(id) {
        return Ok(());
    }
    let opts = {
        use super::core_m::CoreOps as _;
        h.trace_core().options().clone()
    };
    if !private_in_public_option(crate::lean_globals::lean::resolve_name::WARN.get(), &opts) {
        return Ok(());
    }
    let msg = MessageData::compose(
        MessageData::compose(
            str_msg("Private declaration `"),
            crate::data::vocab::message_format::of_const_name_port(id.clone(), false),
        ),
        str_msg(
            "` accessed publicly; this is allowed only because the `backward.privateInPublic` \
             option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this \
             warning.",
        ),
    );
    match r {
        Some(r) => super::log::log_warning_at(h, r, msg),
        None => super::log::log_warning(h, msg),
    }
}

/// `isInaccessiblePrivateName n` (`src/Lean/ResolveName.lean`): `false` for a public name; `true`
/// for a private one read from the exporting view without `backward.privateInPublic`; otherwise
/// (after `checkPrivateInPublic`) whether its module, if imported, was imported without
/// `import all` into a module.
pub fn is_inaccessible_private_name<'a, H: TraceM<'a>>(h: &mut H, n: &Name) -> CoreResult<bool> {
    if !crate::core::private_name::is_private_name(n) {
        return Ok(false);
    }
    let env = env_of(h);
    let opts = {
        use super::core_m::CoreOps as _;
        h.trace_core().options().clone()
    };
    if env.is_exporting()
        && !private_in_public_option(
            crate::lean_globals::lean::resolve_name::PRIVATE_IN_PUBLIC.get(),
            &opts,
        )
    {
        return Ok(true);
    }
    check_private_in_public(h, n)?;
    match crate::env::environment::get_module_idx_for_q(&env, n).get() {
        None => Ok(false),
        Some(idx) => {
            let header = crate::env::environment::header(&env);
            if !header.is_module() {
                return Ok(true);
            }
            let i = idx.to_small().unwrap_or(usize::MAX);
            let import_all = header.modules().get(i).is_some_and(|m| {
                use lean_types::lean::environment::EffectiveImportApi as _;
                use lean_types::lean::setup::ImportApi as _;
                m.to_import().import_all()
            });
            Ok(!import_all)
        }
    }
}

/// `isDefn?`/`isInductiveCore?`/`isCtor?`/`isRec?` (src/Lean/MonadEnv.lean): the constant's info
/// when `findAsync?` gives one of `kind` (its `toConstantInfo`).
fn find_of_kind(
    env: LeanEnvironment,
    n: &Name,
    kind: lean_types::lean::environment::ConstantKind,
) -> Option<ConstantInfo> {
    use lean_types::lean::environment::AsyncConstantInfoApi as _;
    let info = crate::env::environment::find_async_q(env, n.clone(), false)
        .get()
        .cloned()?;
    (info.kind() == kind).then(|| crate::env::environment::aci_to_constant_info(info))
}

/// `getConstInfoDefn`/`Induct`/`Ctor`/`Rec`'s error: ``throwError "`{.ofConstName constName}` is
/// not …"``, `AddErrorMessageContext.add` given.
fn throw_not_kind_with<'a, H: TraceM<'a>, T>(
    h: &mut H,
    n: Name,
    what: &str,
    add: AddErrorContext<'_, H>,
) -> CoreResult<T> {
    let r = h.trace_core().ctx().r#ref().clone();
    let msg = MessageData::compose(
        MessageData::compose(
            str_msg("`"),
            crate::data::vocab::message_format::of_const_name_port(n, false),
        ),
        str_msg(what),
    );
    let (r, msg) = add(h, r, msg)?;
    Err(Exception::error(r, msg))
}

macro_rules! get_const_info_of_kind {
    ($(#[$doc:meta] $name:ident, $name_with:ident, $val:ty, $kind:ident, $view:ident, $what:literal;)*) => {$(
        #[$doc]
        /// (`AddErrorMessageContext.add` given).
        pub fn $name_with<'a, H: TraceM<'a>>(
            h: &mut H,
            n: Name,
            add: AddErrorContext<'_, H>,
        ) -> CoreResult<$val> {
            use lean_types::lean::declaration::ConstantInfoView;
            let info = find_of_kind(
                env_of(h),
                &n,
                lean_types::lean::environment::ConstantKind::$kind,
            );
            // the kind's `toConstantInfo` is always its constructor (Lean's `unreachable!` arm)
            match info.as_ref().map(|c| c.view()) {
                Some(ConstantInfoView::$view { val }) => Ok(val.clone()),
                _ => throw_not_kind_with(h, n, $what, add),
            }
        }

        #[$doc]
        pub fn $name<'a, H: TraceM<'a>>(h: &mut H, n: Name) -> CoreResult<$val> {
            $name_with(h, n, &mut default_add)
        }
    )*};
}

get_const_info_of_kind! {
    /// `getConstInfoDefn constName`: `(← isDefn? constName).getDM (throwError …)`.
    get_const_info_defn, get_const_info_defn_with, lean_types::lean::declaration::DefinitionVal,
        Defn, DefnInfo, "` is not a definition";
    /// `getConstInfoInduct constName`: `(← isInductive? constName).getDM (throwError …)`.
    get_const_info_induct, get_const_info_induct_with, lean_types::lean::declaration::InductiveVal,
        Induct, InductInfo, "` is not an inductive type";
    /// `getConstInfoCtor constName`: `(← isCtor? constName).getDM (throwError …)`.
    get_const_info_ctor, get_const_info_ctor_with, lean_types::lean::declaration::ConstructorVal,
        Ctor, CtorInfo, "` is not a constructor";
    /// `getConstInfoRec constName`: `(← isRec? constName).getDM (throwError …)`.
    get_const_info_rec, get_const_info_rec_with, lean_types::lean::declaration::RecursorVal,
        Recursor, RecInfo, "` is not a recursor";
}

/// `Elab.throwAbortCommand` (src/Lean/Elab/Exception.lean): the internal abort-command exception
/// (an error already reported).
pub fn throw_abort_command<T>() -> CoreResult<T> {
    use lean_types::lean::exception::ExceptionApi as _;
    Err(lean_types::lean::exception::Exception::internal(
        crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// `evalConst α constName checkMeta` (src/Lean/MonadEnv.lean) at a monad at or above `CoreM`: an
/// aborted command when the constant's compilation already failed (`hasCompileError`), else
/// `ofExcept` of the environment's value (its error message thrown).
pub fn eval_const<'a, H: TraceM<'a>>(
    h: &mut H,
    const_name: &Name,
    check_meta: bool,
) -> CoreResult<lean_obj::Obj> {
    use lean_types::init::prelude::ExceptView;
    let env = env_of(h);
    let opts = {
        use super::core_m::CoreOps as _;
        h.trace_core().options().clone()
    };
    if crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(
        env.clone(),
        const_name.clone(),
    ) {
        if crate::data::data::options::meta_restrict_get(&opts) {
            return throw_error(
                h,
                crate::m!(
                    "Cannot evaluate `",
                    crate::data::vocab::message_format::of_const_name_port(
                        const_name.clone(),
                        false
                    ),
                    "`: code generation is disabled by `meta.restrict`"
                ),
            );
        }
        return throw_abort_command();
    }
    let r = crate::env::environment::eval_const(&env, &opts, const_name, check_meta);
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => throw_error(
            h,
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
        ),
        ExceptView::_Phantom(n, ..) => match n {},
    }
}

/// `panic! msg` at a monad whose `Inhabited` default is `throw default` (`CoreM`, `MetaM`,
/// `TermElabM` and the layers above them): Lean's panic report (`panicCore`), then that default's
/// exception (`Exception.error default default`).
pub fn panic_throw_default<T>(msg: lean_obj::LString) -> CoreResult<T> {
    use lean_types::init::prelude::InhabitedApi as _;
    let _: lean_obj::Obj = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0)),
        msg,
    );
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// `throwError msg`, `AddErrorMessageContext.add` given: the error at the current reference.
pub fn throw_error_with<'a, H: TraceM<'a>, T>(
    h: &mut H,
    msg: MessageData,
    add: AddErrorContext<'_, H>,
) -> CoreResult<T> {
    let r = h.trace_core().ctx().r#ref().clone();
    let (r, msg) = add(h, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwError msg` at a monad whose `AddErrorMessageContext` is its `addMessageContext`.
pub fn throw_error<'a, H: TraceM<'a>, T>(h: &mut H, msg: MessageData) -> CoreResult<T> {
    let r = h.trace_core().ctx().r#ref().clone();
    let msg = h.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt ref msg` (src/Lean/Exception.lean: `withRef ref <| throwError msg`) at a monad
/// whose `AddErrorMessageContext` is its `addMessageContext` (`CoreM`, `MetaM` and the layers
/// between): the error at `ref` (the current reference when `ref` has no position, `replaceRef`).
pub fn throw_error_at<'a, H: TraceM<'a>, T>(
    h: &mut H,
    r: &lean_types::init::prelude::Syntax,
    msg: MessageData,
) -> CoreResult<T> {
    let r = slean_init::core_data::init::prelude::replace_ref(r, h.trace_core().ctx().r#ref());
    let msg = h.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}
