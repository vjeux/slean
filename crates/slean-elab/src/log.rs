//! Port of Lean v4.36.0's error and environment helpers at the elaboration monads: `throwError`
//! and `throwErrorAt` (`src/Lean/Exception.lean`), `addMessageContextPartial`
//! (`src/Lean/Message.lean`), `addMacroStack` (`src/Lean/Elab/Util.lean`), `CommandElabM`'s
//! `AddMessageContext` and `AddErrorMessageContext` instances (`src/Lean/Elab/Command.lean`) and
//! the others below; Copyright Microsoft Corporation, Apache 2.0. `logAt` and its forms are
//! slean-core's (`slean_core::rt::log`, re-exported here).
//! The command and term ports call these in place of the compiled call-site specializations.
//!
//! Safe code over lean-types handles (SAFETY.md tier 3).

use crate::command::{get_ref, get_scope};
use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
use lean_types::lean::elab::command::ContextApi as _;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::message::{MessageData, MessageDataContext, MessageDataContextApi};
use lean_types::monad::{CommandM, CoreM};
use lean_types::prelude::*;
pub use slean_core::rt::log::{
    log_at, log_error, log_error_at, log_exception, log_info, log_info_at, log_warning,
    log_warning_at,
};
use slean_core::rt::trace::TraceM;

type CommandResult<T> = Result<T, Exception>;

// ---------------------------------------------------------------------------------------------
// CommandElabM

/// `{}` : `MetavarContext` (its `Inhabited` instance's value).
fn mctx_empty() -> lean_types::lean::metavar_context::MetavarContext {
    lean_types::lean::metavar_context::MetavarContext::cast_ref(
        lean_calls::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
            .get()
            .as_obj(),
    )
    .clone()
}

/// `addMessageContext msg` at `CommandElabM` (`addMessageContextPartial`): the environment
/// (dependency recording off) and the options as the message's context.
pub fn add_message_context(m: &mut CommandM<'_>, msg: MessageData) -> CommandResult<MessageData> {
    use lean_types::lean::elab::command::{StateApi as _, scope::ScopeApi as _};
    let env = m.with_state(|s| s.env().clone());
    let env = lean_calls::lean::environment::set_recording_deps(env, false);
    // `getOptionsUnrestricted` is `getOptions` at `CommandElabM`.
    let opts = get_scope(m)?.opts().clone();
    Ok(MessageData::with_context(
        MessageDataContext::mk(
            env,
            mctx_empty(),
            lean_calls::lean::local_context::EMPTY.get().clone(),
            opts,
        ),
        msg,
    ))
}

/// `addMacroStack msg macroStack` at `CommandElabM`: under `pp.macroStack`, the expansion and
/// each macro it came through.
pub fn add_macro_stack(
    m: &mut CommandM<'_>,
    msg: MessageData,
    macro_stack: &lean_types::List<lean_types::lean::elab::util::MacroStackElem>,
) -> CommandResult<MessageData> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let opts = get_scope(m)?.opts().clone();
    Ok(add_macro_stack_with(opts, msg, macro_stack))
}

/// `addMacroStack msg macroStack` under the options `opts` (the monad's `getOptions`).
pub fn add_macro_stack_with(
    opts: lean_types::lean::data::options::Options,
    msg: MessageData,
    macro_stack: &lean_types::List<lean_types::lean::elab::util::MacroStackElem>,
) -> MessageData {
    use lean_types::lean::data::options::OptionApi;
    use lean_types::lean::elab::util::MacroStackElemApi;
    let o = lean_calls::lean::elab::util::MACRO_STACK.get();
    if !lean_calls::lean::data::options::option_get_bool(
        opts,
        o.name().clone(),
        o.def_value().get(),
    ) {
        return msg;
    }
    let elems: Vec<_> = macro_stack.iter().cloned().collect();
    let Some(top) = elems.first() else {
        return msg;
    };
    let line = || {
        lean_calls::lean::message::of_format(lean_types::init::data::format::basic::Format::line())
    };
    let text = |s: &str| {
        lean_calls::lean::message::of_format(lean_types::init::data::format::basic::Format::text(
            LString::new(s),
        ))
    };
    let with_syntax = |stx: &Syntax| {
        lean_calls::lean::message::indent_d(lean_calls::lean::message::of_syntax(stx.clone()))
    };
    let mut msg = MessageData::compose(
        MessageData::compose(
            MessageData::compose(msg, line()),
            text("with resulting expansion"),
        ),
        with_syntax(top.after()),
    );
    for elem in &elems {
        msg = MessageData::compose(
            MessageData::compose(MessageData::compose(msg, line()), text("while expanding")),
            with_syntax(elem.before()),
        );
    }
    msg
}

/// `AddErrorMessageContext.add ref msg` at `CommandElabM`: the better reference of the macro
/// stack, the message in its context with the macro stack.
pub fn add_error_message_context(
    m: &mut CommandM<'_>,
    r: Syntax,
    msg: MessageData,
) -> CommandResult<(Syntax, MessageData)> {
    let macro_stack = m.ctx().macro_stack().clone();
    let r = lean_calls::lean::elab::util::get_better_ref(&r, &macro_stack);
    let msg = add_message_context(m, msg)?;
    let msg = add_macro_stack(m, msg, &macro_stack)?;
    Ok((r, msg))
}

/// `throwError msg` at `CommandElabM`.
pub fn throw_error<T>(m: &mut CommandM<'_>, msg: MessageData) -> CommandResult<T> {
    let r = get_ref(m)?;
    let (r, msg) = add_error_message_context(m, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt ref msg` at `CommandElabM` (`withRef ref <| throwError msg`).
pub fn throw_error_at<T>(m: &mut CommandM<'_>, r: &Syntax, msg: MessageData) -> CommandResult<T> {
    let current = get_ref(m)?;
    let r = lean_calls::init::prelude::replace_ref(r, &current);
    let (r, msg) = add_error_message_context(m, r, msg)?;
    Err(Exception::error(r, msg))
}

// `logAt` and its forms, `logException` (`src/Lean/Log.lean`, `src/Lean/Exception.lean`) at every
// monad are slean-core's (`slean_core::rt::log`), re-exported at the top of this file.

/// The hierarchical name of `parts`.
fn name_of(parts: &[&str]) -> Name {
    use lean_types::init::prelude::NameApi;
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

// ---------------------------------------------------------------------------------------------
// `withEnv` (`src/Lean/MonadEnv.lean`) and `withExporting` (`src/Lean/Environment.lean`) at
// `CommandElabM`, over a monadic closure.

/// `withEnv env x` at `CommandElabM`: `x` under `env`, the environment restored after (also on
/// error).
pub fn with_env(
    m: &mut CommandM<'_>,
    env: lean_types::lean::environment::LeanEnvironment,
    x: lean_obj::Obj,
) -> CommandResult<lean_obj::Obj> {
    use lean_types::lean::elab::command::StateApi as _;
    let saved = m.with_state(|s| s.env().clone());
    m.state().update(|s| s.with_env(env));
    let r = crate::command::run(m, &x);
    m.state().update(|s| s.with_env(saved));
    r
}

/// `withExporting x isExporting` at `CommandElabM`: `x` with the environment's exporting flag set,
/// restored after (also on error); `x` alone outside a module or when the flag is already so.
pub fn with_exporting(
    m: &mut CommandM<'_>,
    x: lean_obj::Obj,
    is_exporting: bool,
) -> CommandResult<lean_obj::Obj> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.with_state(|s| s.env().clone());
    let old = env.is_exporting();
    if !lean_calls::lean::environment::header(&env).is_module() || old == is_exporting {
        return crate::command::run(m, &x);
    }
    m.state().update(|s| {
        let env = lean_calls::lean::environment::set_exporting(s.env().clone(), is_exporting);
        s.with_env(env)
    });
    let r = crate::command::run(m, &x);
    m.state().update(|s| {
        let env = lean_calls::lean::environment::set_exporting(s.env().clone(), old);
        s.with_env(env)
    });
    r
}

// ---------------------------------------------------------------------------------------------
// `pushScope`, `popScope`, `setDelimitsLocal` and `activateScoped` (`src/Lean/ScopedEnvExtension.lean`)
// at `CommandElabM`: `for ext in (← scopedEnvExtensionsRef.get) do modifyEnv (f ext)`.

type AnyScopedExt = lean_types::lean::scoped_env_extension::ScopedEnvExtension<
    lean_obj::Obj,
    lean_obj::Obj,
    lean_obj::Obj,
>;

fn modify_env_per_scoped_ext(
    m: &mut CommandM<'_>,
    f: impl Fn(
        AnyScopedExt,
        lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::environment::LeanEnvironment,
) {
    use lean_types::lean::elab::command::StateApi as _;
    let r = lean_obj::monad::LeanRef::<lean_obj::LArray<lean_obj::Obj>>::new(
        lean_calls::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("scopedEnvExtensionsRef is a reference");
    for ext in r.get().iter() {
        let ext = AnyScopedExt::from_obj(ext.clone());
        m.state().update(|s| {
            let env = f(ext, s.env().clone());
            s.with_env(env)
        });
    }
}

/// `pushScope` at `CommandElabM`.
pub fn push_scope(m: &mut CommandM<'_>) {
    modify_env_per_scoped_ext(m, |ext, env| {
        lean_calls::lean::scoped_env_extension::scoped_env_extension_push_scope(ext, env)
    });
}

/// `popScope` at `CommandElabM`.
pub fn pop_scope(m: &mut CommandM<'_>) {
    modify_env_per_scoped_ext(m, |ext, env| {
        lean_calls::lean::scoped_env_extension::scoped_env_extension_pop_scope(ext, env)
    });
}

/// `setDelimitsLocal depth` at `CommandElabM`.
pub fn set_delimits_local(m: &mut CommandM<'_>, depth: &Nat) {
    modify_env_per_scoped_ext(m, |ext, env| {
        lean_calls::lean::scoped_env_extension::scoped_env_extension_set_delimits_local(
            ext,
            env,
            depth.clone(),
        )
    });
}

/// `activateScoped namespaceName` at `CommandElabM`.
pub fn activate_scoped(m: &mut CommandM<'_>, namespace_name: &Name) {
    modify_env_per_scoped_ext(m, |ext, env| {
        lean_calls::lean::scoped_env_extension::scoped_env_extension_activate_scoped(
            ext,
            env,
            namespace_name.clone(),
        )
    });
}

// ---------------------------------------------------------------------------------------------
// Declaration ranges at `CommandElabM`: `getDeclarationRange?` and `addDeclarationRangesFromSyntax`
// (`src/Lean/Elab/DeclarationRange.lean`), `addDeclarationRanges` and `findDeclarationRangesCore?`
// (`src/Lean/DeclarationRange.lean`).

/// `getDeclarationRange? stx` at `CommandElabM`: the range of `stx` in the file, if it has one.
pub fn get_declaration_range_q<M: EnvFileMapM>(
    m: &mut M,
    stx: &Syntax,
) -> lean_types::Option<lean_types::lean::data::declaration_range::DeclarationRange> {
    use lean_types::lean::syntax::RangeApi;
    let Some(range) = lean_calls::lean::syntax::syntax_get_range_q(stx, false)
        .get()
        .cloned()
    else {
        return lean_types::Option::none();
    };
    let file_map = m.file_map();
    lean_types::Option::some(lean_calls::lean::data::lsp::utf16::of_string_positions(
        file_map,
        range.start(),
        range.stop(),
    ))
}

/// `addDeclarationRanges declName declRanges` at `CommandElabM`: the first ranges recorded for a
/// name stay.
pub fn add_declaration_ranges<M: EnvFileMapM>(
    m: &mut M,
    decl_name: Name,
    ranges: lean_types::lean::data::declaration_range::DeclarationRanges,
) {
    use lean_types::lean::environment::AsyncModeApi;
    if lean_calls::init::prelude::name_beq(&decl_name, &Name::anonymous()) {
        return;
    }
    let env = m.env();
    let ext = lean_calls::lean::declaration_range::DECL_RANGE_EXT.get();
    let default = lean_types::init::prelude::Inhabited::from_obj(
        lean_calls::lean::data::declaration_range::INST_INHABITED_DECLARATION_RANGES_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    if lean_calls::lean::env_extension::contains(
        default,
        ext,
        env,
        decl_name.clone(),
        &lean_types::lean::environment::AsyncMode::local(),
    ) {
        return;
    }
    let env =
        lean_calls::lean::env_extension::insert(ext.clone(), m.env(), decl_name, ranges, false);
    m.set_env(env);
}

/// `addDeclarationRangesFromSyntax declName rangeStx selectionRangeStx` at `CommandElabM`: nothing
/// when `rangeStx` has no range (partial syntax); the selection range defaults to the range.
pub fn add_declaration_ranges_from_syntax<M: EnvFileMapM>(
    m: &mut M,
    decl_name: Name,
    range_stx: &Syntax,
    selection_range_stx: &Syntax,
) {
    use lean_types::lean::data::declaration_range::{DeclarationRanges, DeclarationRangesApi};
    let Some(range) = get_declaration_range_q(m, range_stx).get().cloned() else {
        return;
    };
    let selection = get_declaration_range_q(m, selection_range_stx)
        .get()
        .cloned()
        .unwrap_or_else(|| range.clone());
    add_declaration_ranges(m, decl_name, DeclarationRanges::mk(range, selection));
}

/// `findDeclarationRangesCore? declName` at `CommandElabM`: the exported ranges, else the
/// server-level ones.
pub fn find_declaration_ranges_core_q<M: EnvFileMapM>(
    m: &mut M,
    decl_name: &Name,
) -> lean_types::Option<lean_types::lean::data::declaration_range::DeclarationRanges> {
    let env = m.env();
    let ext = lean_calls::lean::declaration_range::DECL_RANGE_EXT.get();
    let default = || {
        lean_types::init::prelude::Inhabited::from_obj(
            lean_calls::lean::data::declaration_range::INST_INHABITED_DECLARATION_RANGES_DEFAULT
                .get()
                .clone()
                .into_obj(),
        )
    };
    // `ext.toEnvExtension.asyncMode`: a map-declaration extension is a persistent one, whose
    // first field is its environment extension.
    let async_mode = lean_types::lean::environment::AsyncMode::from_obj(
        ext.as_obj()
            .ctor()
            .expect("MapDeclarationExtension")
            .field(0)
            .ctor()
            .expect("EnvExtension")
            .field(2)
            .clone(),
    );
    // `OLeanLevel.exported` is 0, `.server` 1.
    let r = lean_calls::lean::env_extension::find_q(
        default(),
        ext,
        env.clone(),
        decl_name.clone(),
        &async_mode,
        0,
    );
    if r.get().is_some() {
        return r;
    }
    lean_calls::lean::env_extension::find_q(default(), ext, env, decl_name.clone(), &async_mode, 1)
}

// ---------------------------------------------------------------------------------------------
// `CommandElabM` as the monad of `set_option`'s elaboration (crate::set_option).

impl crate::set_option::SetOptionM for CommandM<'_> {
    fn get_ref(&mut self) -> Syntax {
        self.ctx().r#ref().clone()
    }
    fn get_options(&mut self) -> lean_types::lean::data::options::Options {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        get_scope(self)
            .expect("the scope stack is never empty")
            .opts()
            .clone()
    }
    fn throw_error<T>(&mut self, msg: MessageData) -> Result<T, Exception> {
        throw_error(self, msg)
    }
    fn log_warning(&mut self, msg: MessageData) -> Result<(), Exception> {
        log_warning(self, msg)
    }
}

// ---------------------------------------------------------------------------------------------
// `throwError`/`throwErrorAt` at `TermElabM`, with its `AddErrorMessageContext` instance
// (`src/Lean/Elab/Term/TermElabM.lean`): the macro stack's better reference and expansions.

/// `AddErrorMessageContext.add ref msg` at `TermElabM`.
fn term_add_error_message_context(
    m: &mut lean_types::monad::TermM<'_>,
    r: Syntax,
    msg: MessageData,
) -> Result<(Syntax, MessageData), Exception> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let macro_stack = m.ctx().macro_stack().clone();
    let r = lean_calls::lean::elab::util::get_better_ref(&r, &macro_stack);
    let msg = m.add_message_context(msg)?;
    let opts = m.trace_core().ctx().to_cold().options().clone();
    let msg = add_macro_stack_with(opts, msg, &macro_stack);
    Ok((r, msg))
}

/// `throwError msg` at `TermElabM`.
pub fn term_throw_error<T>(
    m: &mut lean_types::monad::TermM<'_>,
    msg: MessageData,
) -> Result<T, Exception> {
    let r = m.trace_core().ctx().r#ref().clone();
    let (r, msg) = term_add_error_message_context(m, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt ref msg` at `TermElabM` (`withRef ref <| throwError msg`).
pub fn term_throw_error_at<T>(
    m: &mut lean_types::monad::TermM<'_>,
    r: &Syntax,
    msg: MessageData,
) -> Result<T, Exception> {
    let current = m.trace_core().ctx().r#ref().clone();
    let r = lean_calls::init::prelude::replace_ref(r, &current);
    let (r, msg) = term_add_error_message_context(m, r, msg)?;
    Err(Exception::error(r, msg))
}

// ---------------------------------------------------------------------------------------------
// `throwErrorAt` and `logException` at the monads over `CoreM` without their own error context
// (`MetaM`: the default `AddErrorMessageContext`, the message in its context).

/// `throwErrorAt ref msg` at `MetaM`.
pub fn meta_throw_error_at<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    r: &Syntax,
    msg: MessageData,
) -> Result<T, Exception> {
    let current = m.trace_core().ctx().r#ref().clone();
    let r = lean_calls::init::prelude::replace_ref(r, &current);
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

// ---------------------------------------------------------------------------------------------
// `mkFreshId` (`src/Init/Meta/Defs.lean`) and `mkFreshFVarId` (`src/Lean/Expr.lean`) at `MetaM`
// (its name generator is `CoreM`'s).

/// `mkFreshFVarId` at `MetaM`: the generator's current name, the generator advanced.
pub fn meta_mk_fresh_fvar_id(
    m: &mut lean_types::monad::MetaM<'_>,
) -> lean_types::lean::expr::FVarId {
    use lean_types::init::meta_types::NameGeneratorApi;
    use lean_types::init::prelude::NameApi;
    use lean_types::lean::expr::FVarIdApi;
    let ngen = m.inner().with_state(|s| s.ngen().clone());
    let idx = ngen.idx().clone();
    let fresh = Name::num(ngen.name_prefix().clone(), idx.clone());
    let next = ngen.with_idx(idx.add(&Nat::small(1)));
    m.inner_mut().state().update(|s| s.with_ngen(next));
    lean_types::lean::expr::FVarId::mk(fresh)
}

// ---------------------------------------------------------------------------------------------
// Unknown constants (`src/Lean/Exception.lean`): `mkUnknownIdentifierMessage`, and
// `throwUnknownConstantAt`, `getConstInfo`, `mkConstWithLevelParams` (`src/Lean/MonadEnv.lean`)
// and `addConstInfo` (`src/Lean/Elab/InfoTree/Main.lean`) at the monads the ports use.

/// `mkUnknownIdentifierMessage msg declHint` (its only effect is reading the environment): a
/// note when `declHint` exists but is private or privately imported; tagged as an unknown
/// identifier.
pub fn mk_unknown_identifier_message(
    env: &lean_types::lean::environment::LeanEnvironment,
    msg: MessageData,
    decl_hint: &Name,
) -> MessageData {
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    let mut msg = msg;
    if !lean_calls::init::prelude::name_beq(decl_hint, &Name::anonymous()) && env.is_exporting() {
        let private_env = lean_calls::lean::environment::set_exporting(env.clone(), false);
        if lean_calls::lean::environment::contains(private_env.clone(), decl_hint.clone(), true) {
            let c = MessageData::with_context(
                MessageDataContext::mk(
                    private_env,
                    mctx_empty(),
                    lean_calls::lean::local_context::EMPTY.get().clone(),
                    lean_calls::lean::data::options::get_empty(lean_obj::Obj::boxed(0)),
                ),
                lean_calls::lean::message::of_const_name(decl_hint.clone(), false),
            );
            let note = match lean_calls::lean::environment::get_module_idx_for_q(env, decl_hint)
                .get()
                .cloned()
            {
                None => MessageData::compose(
                    MessageData::compose(s("A private declaration `"), c),
                    s(
                        "` (from the current module) exists but would need to be public to access here.",
                    ),
                ),
                Some(idx) => {
                    let names = lean_calls::lean::environment::header(env)
                        .module_names()
                        .clone();
                    let module = idx
                        .to_u64()
                        .and_then(|i| names.get(i as usize).cloned())
                        .unwrap_or_else(Name::anonymous);
                    if lean_calls::lean::private_name::is_private_name(decl_hint) {
                        MessageData::compose(
                            MessageData::compose(
                                MessageData::compose(
                                    MessageData::compose(s("A private declaration `"), c),
                                    s("` (from `"),
                                ),
                                lean_calls::lean::message::of_name(module),
                            ),
                            s("`) exists but would need to be public to access here."),
                        )
                    } else {
                        MessageData::compose(
                            MessageData::compose(
                                MessageData::compose(
                                    MessageData::compose(s("A public declaration `"), c),
                                    s(
                                        "` exists but is imported privately; consider adding `public import ",
                                    ),
                                ),
                                lean_calls::lean::message::of_name(module),
                            ),
                            s("`."),
                        )
                    }
                }
            };
            msg = MessageData::compose(msg, lean_calls::lean::message::note(note));
        }
    }
    MessageData::tagged(
        lean_calls::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
            .get()
            .clone(),
        msg,
    )
}

/// ``m!"Unknown constant `{.ofConstName constName}`"``.
fn unknown_constant_msg(n: &Name) -> MessageData {
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    MessageData::compose(
        MessageData::compose(
            s("Unknown constant `"),
            lean_calls::lean::message::of_const_name(n.clone(), false),
        ),
        s("`"),
    )
}

/// `throwUnknownConstant constName` at `CommandElabM`.
pub fn throw_unknown_constant<T>(m: &mut CommandM<'_>, n: &Name) -> CommandResult<T> {
    use lean_types::lean::elab::command::StateApi as _;
    let r = get_ref(m)?;
    let env = m.with_state(|s| s.env().clone());
    let msg = mk_unknown_identifier_message(&env, unknown_constant_msg(n), n);
    throw_error_at(m, &r, msg)
}

/// `throwUnknownConstant constName` at `TermElabM`.
pub fn term_throw_unknown_constant<T>(
    m: &mut lean_types::monad::TermM<'_>,
    n: &Name,
) -> Result<T, Exception> {
    slean_core::rt::monad_env::throw_unknown_constant_with(
        m,
        n.clone(),
        &mut term_add_error_message_context,
    )
}

/// `getConstInfo constName` at `TermElabM`.
pub fn term_get_const_info(
    m: &mut lean_types::monad::TermM<'_>,
    n: &Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    slean_core::rt::monad_env::get_const_info_with(
        m,
        n.clone(),
        &mut term_add_error_message_context,
    )
}

/// `mkConstWithLevelParams constName` at `CommandElabM`: `getConstVal`, then the constant at its
/// own universe parameters.
pub fn mk_const_with_level_params(
    m: &mut CommandM<'_>,
    n: &Name,
) -> CommandResult<lean_types::lean::expr::Expr> {
    use lean_types::lean::declaration::ConstantValApi;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::expr::ExprApi;
    use lean_types::lean::level::{Level, LevelApi};
    let env = m.with_state(|s| s.env().clone());
    let Some(val) = lean_calls::lean::environment::find_const_val_q(env, n.clone(), false)
        .get()
        .cloned()
    else {
        return throw_unknown_constant(m, n);
    };
    let levels: Vec<Level> = val
        .level_params()
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    Ok(lean_types::lean::expr::Expr::r#const(
        n.clone(),
        lean_types::List::from_vec(levels),
    ))
}

/// `addConstInfo stx n expectedType?` at `CommandElabM`.
pub fn add_const_info(
    m: &mut CommandM<'_>,
    stx: &Syntax,
    n: &Name,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
) -> CommandResult<()> {
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi, Info, InfoApi, TermInfo, TermInfoApi,
    };
    let expr = mk_const_with_level_params(m, n)?;
    let info = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx.clone()),
        lean_calls::lean::local_context::EMPTY.get().clone(),
        expected_type,
        expr,
        false,
        false,
    );
    crate::info_tree::main::push_info_leaf(m, Info::of_term_info(info));
    Ok(())
}

/// `mkConstWithLevelParams constName` at `TermElabM`.
pub fn term_mk_const_with_level_params(
    m: &mut lean_types::monad::TermM<'_>,
    n: &Name,
) -> Result<lean_types::lean::expr::Expr, Exception> {
    use lean_types::lean::declaration::ConstantValApi;
    use lean_types::lean::expr::ExprApi;
    use lean_types::lean::level::{Level, LevelApi};
    let env = m.trace_core().with_state(|s| s.env().clone());
    let Some(val) = lean_calls::lean::environment::find_const_val_q(env, n.clone(), false)
        .get()
        .cloned()
    else {
        return term_throw_unknown_constant(m, n);
    };
    let levels: Vec<Level> = val
        .level_params()
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    Ok(lean_types::lean::expr::Expr::r#const(
        n.clone(),
        lean_types::List::from_vec(levels),
    ))
}

// ---------------------------------------------------------------------------------------------
// `withSaveInfoContext` (`src/Lean/Elab/InfoTree/Main.lean`) at `TermElabM`.

/// `CommandContextInfo.save` at `TermElabM`.
fn term_command_context_info_save(
    m: &mut lean_types::monad::TermM<'_>,
) -> lean_types::lean::elab::info_tree::types::CommandContextInfo {
    use lean_types::lean::elab::info_tree::types::{CommandContextInfo, CommandContextInfoApi};
    use lean_types::lean::meta::basic::StateApi as _;
    let core = m.trace_core();
    let env = core.with_state(|s| s.env().clone());
    let ngen = core.with_state(|s| s.ngen().clone());
    let cold = core.ctx().to_cold().clone();
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    CommandContextInfo::mk(
        env,
        lean_types::Option::none(),
        cold.file_map().clone(),
        mctx,
        cold.options().clone(),
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        ngen,
    )
}

/// `withSaveInfoContext x` at `TermElabM`: the trees `x` adds (also on error) wrapped in the
/// command context, after the trees from before.
pub fn term_with_save_info_context(
    m: &mut lean_types::monad::TermM<'_>,
    x: lean_obj::Obj,
) -> Result<lean_obj::Obj, Exception> {
    use crate::info_tree::main::InfoTreeM;
    use lean_types::lean::elab::info_tree::types::{
        InfoStateApi, InfoTree, InfoTreeApi, PartialContextInfo, PartialContextInfoApi,
    };
    if !m.get_info_state().enabled() {
        return crate::command::run(m, &x);
    }
    let trees_saved = crate::info_tree::main::get_reset_info_trees(m);
    let r = crate::command::run(m, &x);
    let st = m.get_info_state();
    let mut all = trees_saved;
    for tree in lean_calls::lean::data::persistent_array::to_array(st.trees()).iter() {
        let tree =
            lean_calls::lean::elab::info_tree::basic::substitute(tree.clone(), st.assignment());
        let ctx = term_command_context_info_save(m);
        all = lean_calls::lean::data::persistent_array::push(
            all,
            InfoTree::context(PartialContextInfo::command_ctx(ctx), tree),
        );
    }
    m.modify_info_state(|s| s.with_trees(all));
    r
}

/// The environment and file map of a monad (`MonadEnv`, `MonadFileMap`), for the declaration range
/// functions.
pub trait EnvFileMapM {
    fn env(&mut self) -> lean_types::lean::environment::LeanEnvironment;
    fn set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment);
    fn file_map(&mut self) -> lean_types::lean::data::position::FileMap;
}

impl EnvFileMapM for CommandM<'_> {
    fn env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        use lean_types::lean::elab::command::StateApi as _;
        self.state().update(|s| s.with_env(env));
    }
    fn file_map(&mut self) -> lean_types::lean::data::position::FileMap {
        self.ctx().file_map().clone()
    }
}

impl EnvFileMapM for lean_types::monad::TermM<'_> {
    fn env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        self.trace_core().with_state(|s| s.env().clone())
    }
    fn set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        // `MetaM`'s `modifyEnv` (lifted): Core's environment set, Core's and Meta's caches reset.
        slean_meta::imports::meta_modify_env(self.inner_mut(), |_| env);
    }
    fn file_map(&mut self) -> lean_types::lean::data::position::FileMap {
        self.trace_core().ctx().to_cold().file_map().clone()
    }
}

/// `addDeclarationRangesForBuiltin declName modsStx declStx`: nothing for `example`; the
/// modifiers and the declaration's range, its name's (or keyword's) as the selection range.
pub fn add_declaration_ranges_for_builtin<M: EnvFileMapM>(
    m: &mut M,
    decl_name: Name,
    mods_stx: Syntax,
    decl_stx: Syntax,
) {
    if lean_calls::init::prelude::name_beq(
        &lean_calls::init::prelude::get_kind(decl_stx.clone()),
        EXAMPLE_KIND.get(),
    ) {
        return;
    }
    let stx = lean_calls::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![
        mods_stx,
        decl_stx.clone(),
    ]));
    let sel = crate::declaration_range::get_declaration_selection_ref(decl_stx);
    add_declaration_ranges_from_syntax(m, decl_name, &stx, &sel);
}

static EXAMPLE_KIND: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "example"]));

// ---------------------------------------------------------------------------------------------
// `ensureNonAmbiguous` (`src/Lean/ResolveName.lean`) at `TermElabM`.

/// `ensureNonAmbiguous id cs` at `TermElabM`: the only candidate, else an error listing them
/// (`unreachable!` for none: Lean's panic message, then `pure default`).
pub fn term_ensure_non_ambiguous(
    m: &mut lean_types::monad::TermM<'_>,
    id: Syntax,
    cs: lean_types::List<Name>,
) -> Result<Name, Exception> {
    use lean_types::lean::expr::ExprApi;
    let cs: Vec<Name> = cs.iter().cloned().collect();
    match cs.len() {
        0 => {
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.ResolveName"),
                &LString::new("Lean.ensureNonAmbiguous"),
                Nat::small(429),
                Nat::small(11),
                &LString::new("unreachable code has been reached"),
            );
            // The monad's `Inhabited` is `instInhabitedOfMonad`: `pure default`.
            let default = lean_types::init::prelude::Inhabited::<Name>::from_obj(
                Name::anonymous().into_obj(),
            );
            Ok(lean_calls::init::prelude::panic_core(&default, msg))
        }
        1 => Ok(cs[0].clone()),
        _ => {
            let id_str = lean_calls::init::data::format::basic::pretty(
                lean_calls::init::data::format::syntax::format_stx(
                    id.clone(),
                    lean_types::Option::none(),
                    false,
                ),
                lean_calls::init::data::format::basic::DEF_WIDTH.get(),
                Nat::small(0),
                Nat::small(0),
            );
            // `toString (cs.map mkConst)`: `List.toString` over `Expr.dbgToString`.
            let items: Vec<String> = cs
                .iter()
                .map(|c| {
                    let e =
                        lean_types::lean::expr::Expr::r#const(c.clone(), lean_types::List::nil());
                    lean_calls::lean::expr::dbg_to_string(&e)
                        .as_str()
                        .to_string()
                })
                .collect();
            let s = format!(
                "ambiguous identifier `{}`, possible interpretations: [{}]",
                id_str.as_str(),
                items.join(", ")
            );
            let msg = lean_calls::lean::message::of_format(
                lean_types::init::data::format::basic::Format::text(LString::new(&s)),
            );
            term_throw_error_at(m, &id, msg)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// `recordIndirectModUse` (`src/Lean/ExtraModUses.lean`) at `TermElabM`.

static TRACE_EXTRA_MOD_USES: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name_of(&["extraModUses"]));

/// `recordIndirectModUse kind declName` at `TermElabM`: the use recorded (and traced) unless the
/// file already has it.
pub fn term_record_indirect_mod_use(
    m: &mut lean_types::monad::TermM<'_>,
    kind: LString,
    decl_name: Name,
) -> Result<(), Exception> {
    use lean_types::lean::environment::{
        AsyncModeApi, EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi, WriteLog,
        WriteLogApi,
    };
    use lean_types::lean::extra_mod_uses::{IndirectModUse, IndirectModUseApi};
    let env = m.trace_core().with_state(|s| s.env().clone());
    let ext = lean_calls::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get();
    let entries: lean_types::List<IndirectModUse> =
        lean_calls::lean::env_extension::get_entries::<IndirectModUse, lean_obj::Obj>(
            lean_types::init::prelude::Inhabited::from_obj(lean_obj::Obj::boxed(0)),
            ext,
            env,
            &lean_types::lean::environment::AsyncMode::main_only(),
        );
    if entries.iter().any(|e| {
        e.kind().as_str() == kind.as_str()
            && lean_calls::init::prelude::name_beq(e.decl_name(), &decl_name)
    }) {
        return Ok(());
    }
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    let (kind2, decl_name2) = (kind.clone(), decl_name.clone());
    slean_core::rt::trace::trace(m, TRACE_EXTRA_MOD_USES.get(), move || {
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        s("recording indirect mod use of `"),
                        lean_calls::lean::message::of_name(decl_name2),
                    ),
                    s("` ("),
                ),
                lean_calls::lean::message::string_to_message_data(kind2),
            ),
            s(")"),
        )
    })?;
    let entry = IndirectModUse::mk(kind, decl_name);
    let ext: PersistentEnvExtension<IndirectModUse, IndirectModUse, lean_obj::Obj> =
        lean_obj::Value::from_obj(ext.clone());
    let async_mode = ext.to_env_extension().async_mode().clone();
    slean_meta::imports::meta_modify_env(m.inner_mut(), |env| {
        lean_calls::lean::environment::add_entry(
            ext,
            env,
            entry,
            &async_mode,
            Name::anonymous(),
            WriteLog::missing(),
        )
    });
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// `isMutualInductive` (`src/Lean/Elab/MutualInductive.lean`) at `CommandElabM`.

/// `isMutualInductive stx`: every command of the `mutual` block has an inductive elaborator
/// (`isInductiveCommand`).
pub fn is_mutual_inductive(m: &mut CommandM<'_>, stx: &Syntax) -> bool {
    use lean_types::lean::elab::command::StateApi as _;
    let env = m.with_state(|s| s.env().clone());
    let attr = lean_calls::lean::elab::mutual_inductive::INDUCTIVE_ELAB_ATTR.get();
    crate::quot::args(&crate::quot::arg(stx, 1))
        .iter()
        .all(|elem| {
            let kind = lean_calls::init::prelude::get_kind(crate::quot::arg(elem, 1));
            !lean_calls::lean::keyed_decls_attribute::get_entries(attr, env.clone(), &kind).is_nil()
        })
}

// ---------------------------------------------------------------------------------------------
// `checkSyntaxNodeKind` and `checkSyntaxNodeKindAtNamespaces` (`src/Lean/Elab/Util.lean`) at
// `CoreM` (as `liftCoreM` runs them).

/// `throwError msg` at `CoreM`: the current reference, the message in its context.
pub fn core_throw_error<T>(m: &mut CoreM<'_>, msg: MessageData) -> Result<T, Exception> {
    let r = m.ctx().r#ref().clone();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `checkSyntaxNodeKind k`: `k` (or its private name, outside the exported scope) when a syntax
/// node kind; else an error.
pub fn check_syntax_node_kind(m: &mut CoreM<'_>, k: &Name) -> Result<Name, Exception> {
    use lean_types::lean::environment::LeanEnvironmentApi;
    let env = m.with_state(|s| s.env().clone());
    if lean_calls::lean::parser::extension::is_valid_syntax_node_kind(env.clone(), k.clone()) {
        return Ok(k.clone());
    }
    if !env.is_exporting() && !lean_calls::lean::private_name::is_private_name(k) {
        let k = lean_calls::lean::modifiers::mk_private_name(&env, k.clone());
        if lean_calls::lean::parser::extension::is_valid_syntax_node_kind(env, k.clone()) {
            return Ok(k);
        }
    }
    core_throw_error(
        m,
        lean_calls::lean::message::string_to_message_data(LString::new("failed")),
    )
}

/// `checkSyntaxNodeKindAtNamespaces k ns`: `k` under the innermost namespace prefix where it is a
/// syntax node kind (`<|>` catches all but interrupts and runtime errors), else at the root.
pub fn check_syntax_node_kind_at_namespaces(
    m: &mut CoreM<'_>,
    k: &Name,
    ns: &Name,
) -> Result<Name, Exception> {
    use lean_types::init::prelude::NameView;
    match ns.view() {
        NameView::Str { pre, .. } => {
            let pre = pre.clone();
            match check_syntax_node_kind(
                m,
                &lean_calls::init::prelude::name_append(ns.clone(), k.clone()),
            ) {
                Ok(r) => Ok(r),
                Err(ex)
                    if lean_calls::lean::exception::is_interrupt(&ex)
                        || lean_calls::lean::core_m::is_runtime(ex.clone()) =>
                {
                    Err(ex)
                }
                Err(_) => check_syntax_node_kind_at_namespaces(m, k, &pre),
            }
        }
        NameView::Anonymous => check_syntax_node_kind(m, k),
        _ => core_throw_error(
            m,
            lean_calls::lean::message::string_to_message_data(LString::new("failed")),
        ),
    }
}

// ---------------------------------------------------------------------------------------------
// `resolveNamespaceCore` and `resolveNamespace` (`src/Lean/ResolveName.lean`) at `CommandElabM`.

/// `resolveNamespaceCore id allowEmpty` at `CommandElabM`: the namespaces `id` can name in the
/// current scope.
pub fn resolve_namespace_core(
    m: &mut CommandM<'_>,
    id: &Name,
    allow_empty: bool,
) -> CommandResult<lean_types::List<Name>> {
    use lean_types::lean::elab::command::{StateApi as _, scope::ScopeApi as _};
    let env = m.with_state(|s| s.env().clone());
    let scope = get_scope(m)?;
    let nss = lean_calls::lean::resolve_name::resolve_name_resolve_namespace(
        env,
        scope.curr_namespace().clone(),
        scope.open_decls().clone(),
        id.clone(),
    );
    if !allow_empty && nss.is_nil() {
        let s = format!(
            "unknown namespace `{}`",
            lean_calls::init::data::to_string::name::to_string(id.clone(), true).as_str()
        );
        return throw_error(
            m,
            lean_calls::lean::message::of_format(
                lean_types::init::data::format::basic::Format::text(LString::new(&s)),
            ),
        );
    }
    Ok(nss)
}

/// `resolveNamespace id` at `CommandElabM`: the identifier's preresolved namespaces, else
/// `resolveNamespaceCore` at the identifier.
pub fn resolve_namespace(
    m: &mut CommandM<'_>,
    stx: &Syntax,
) -> CommandResult<lean_types::List<Name>> {
    use lean_types::init::prelude::{PreresolvedView, SyntaxView};
    match stx.view() {
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            let pre: Vec<Name> = preresolved
                .iter()
                .filter_map(|p| match p.view() {
                    PreresolvedView::Namespace { ns } => Some(ns.clone()),
                    _ => None,
                })
                .collect();
            if pre.is_empty() {
                let val = val.clone();
                crate::builtin_command::with_ref_cmd(m, stx, move |m| {
                    resolve_namespace_core(m, &val, false)
                })
            } else {
                Ok(lean_types::List::from_vec(pre))
            }
        }
        _ => throw_error_at(
            m,
            stx,
            lean_calls::lean::message::of_format(
                lean_types::init::data::format::basic::Format::text(LString::new(
                    "expected identifier",
                )),
            ),
        ),
    }
}

// ---------------------------------------------------------------------------------------------
// `Term.withMacroExpansion` (`src/Lean/Elab/Term/TermElabM.lean`) at `TermElabM`.

/// `withMacroExpansion beforeStx afterStx x` at `TermElabM`: `x` under the expansion on the macro
/// stack, its info trees under a macro-expansion node.
pub fn term_with_macro_expansion(
    m: &mut lean_types::monad::TermM<'_>,
    before: Syntax,
    after: Syntax,
    x: lean_obj::Obj,
) -> Result<lean_obj::Obj, Exception> {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoApi, MacroExpansionInfo, MacroExpansionInfoApi,
    };
    use lean_types::lean::meta::basic::ContextApi as _;
    // `getLCtx`: the reader's local context, the same before and after `x`.
    let lctx = m.inner().ctx().lctx().clone();
    let (b, a) = (before.clone(), after.clone());
    crate::info_tree::main::with_info_context(
        m,
        move |m| crate::term::term_elab_m::with_push_macro_expansion_stack(m, before, after, x),
        move |_| {
            Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                lctx, b, a,
            )))
        },
    )
}

// ---------------------------------------------------------------------------------------------
// `logLint`/`logLintIf` (`src/Lean/Linter/Init.lean`) and `elabVisibility`
// (`src/Lean/Elab/DeclModifiers.lean`) at `CommandElabM`.

/// `(← getOptions).toLinterOptions` at `CommandElabM`: the options with the merged linter sets.
fn command_linter_options(
    m: &mut CommandM<'_>,
) -> CommandResult<lean_types::lean::linter::init::LinterOptions> {
    use lean_types::lean::elab::command::{StateApi as _, scope::ScopeApi as _};
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::linter::init::{LinterOptions, LinterOptionsApi};
    let opts = get_scope(m)?.opts().clone();
    let env = m.with_state(|s| s.env().clone());
    let ext = lean_calls::lean::linter::init::LINTER_SETS_EXT.get();
    let async_mode = ext.to_env_extension().async_mode().clone();
    let st = lean_calls::lean::environment::get_state(
        lean_calls::lean::linter::init::INST_INHABITED_LINTER_SETS_STATE
            .get()
            .clone(),
        ext,
        env,
        &async_mode,
        Name::anonymous(),
        false,
    );
    // `.merged`, the state's first field.
    let merged = st
        .as_obj()
        .ctor()
        .expect("LinterSetsState")
        .field(0)
        .clone();
    Ok(LinterOptions::mk(opts, merged))
}

/// `logLint linterOption stx msg` at `CommandElabM`: a warning at `stx` tagged with the option
/// and as a linter message, with how to disable it.
pub fn log_lint(
    m: &mut CommandM<'_>,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: &Syntax,
    msg: MessageData,
) -> CommandResult<()> {
    use lean_types::lean::data::options::OptionApi;
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    let disable = lean_calls::lean::message::note(MessageData::compose(
        MessageData::compose(
            s("This linter can be disabled with `set_option "),
            lean_calls::lean::message::of_name(opt.name().clone()),
        ),
        s(" false`"),
    ));
    let msg = MessageData::of_originating_syntax(
        stx.clone(),
        MessageData::tagged(
            opt.name().clone(),
            MessageData::tagged(
                lean_calls::lean::linter::init::LINTER_MESSAGE_TAG
                    .get()
                    .clone(),
                MessageData::compose(msg, disable),
            ),
        ),
    );
    log_warning_at(m, stx, msg)
}

/// `logLintIf linterOption stx msg` at `CommandElabM`: `logLint` when the linter is on.
pub fn log_lint_if(
    m: &mut CommandM<'_>,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: &Syntax,
    msg: MessageData,
) -> CommandResult<()> {
    let o = command_linter_options(m)?;
    if lean_calls::lean::linter::init::get_linter_value(opt, &o) {
        log_lint(m, opt, stx, msg)?;
    }
    Ok(())
}

static VISIBILITY_PRIVATE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "private"]));
static VISIBILITY_PUBLIC: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "public"]));

/// `elabVisibility vis? isExample` at `CommandElabM`: `regular` (0), `private` (1) or `public`
/// (2), linting a written modifier that has no effect.
pub fn elab_visibility(
    m: &mut CommandM<'_>,
    vis_q: lean_types::Option<Syntax>,
    is_example: bool,
) -> CommandResult<u8> {
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.with_state(|s| s.env().clone());
    let Some(v) = vis_q.get().cloned() else {
        return Ok(0);
    };
    let original = || {
        matches!(
            lean_calls::init::prelude::get_head_info(&v).view(),
            SourceInfoView::Original { .. }
        )
    };
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    let is_module = || lean_calls::lean::environment::header(&env).is_module();
    let opt = lean_calls::lean::elab::decl_modifiers::REDUNDANT_VISIBILITY.get();
    if lean_calls::init::prelude::is_of_kind(v.clone(), VISIBILITY_PRIVATE.get()) {
        if original() && is_module() && !env.is_exporting() {
            log_lint_if(
                m,
                opt,
                &v,
                s(
                    "`private` has no effect in a `module` file outside `public section`; declarations are already `private` by default",
                ),
            )?;
        }
        return Ok(1);
    }
    if lean_calls::init::prelude::is_of_kind(v.clone(), VISIBILITY_PUBLIC.get()) {
        if original() && ((env.is_exporting() && !is_example) || !is_module()) {
            let suffix = if is_module() {
                " inside a `public section`"
            } else {
                ""
            };
            let msg = MessageData::compose(
                MessageData::compose(s("`public` is the default visibility"), s(suffix)),
                s("; the modifier has no effect"),
            );
            log_lint_if(m, opt, &v, msg)?;
        }
        return Ok(2);
    }
    throw_error_at(m, &v, s("unexpected visibility modifier"))
}

/// `throwError msg` at `MetaM` (the default `AddErrorMessageContext`).
pub fn meta_throw_error<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: MessageData,
) -> Result<T, Exception> {
    let r = m.trace_core().ctx().r#ref().clone();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `addConstInfo stx n expectedType?` at `TermElabM`.
pub fn term_add_const_info(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
    n: &Name,
    expected_type: lean_types::Option<lean_types::lean::expr::Expr>,
) -> Result<(), Exception> {
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi, Info, InfoApi, TermInfo, TermInfoApi,
    };
    let expr = term_mk_const_with_level_params(m, n)?;
    let info = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx.clone()),
        lean_calls::lean::local_context::EMPTY.get().clone(),
        expected_type,
        expr,
        false,
        false,
    );
    crate::info_tree::main::push_info_leaf(m, Info::of_term_info(info));
    Ok(())
}

/// `withExporting (isExporting := e) x` at `TermElabM` (src/Lean/Environment.lean): as
/// `slean_meta::imports::with_exporting` (no `modifyEnv` outside a `module` file or when the flag
/// already has the value), `modifyEnv` being `MetaM`'s; the flag restored after `x`, error or not.
pub fn term_with_exporting<T>(
    m: &mut lean_types::monad::TermM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.trace_core().with_state(|s| s.env().clone());
    let (is_module, old) = (
        lean_calls::lean::environment::header(&env).is_module(),
        env.is_exporting(),
    );
    if !is_module || old == is_exporting {
        return x(m);
    }
    slean_meta::imports::meta_modify_env(m.inner_mut(), |env| {
        lean_calls::lean::environment::set_exporting(env, is_exporting)
    });
    let r = x(m);
    slean_meta::imports::meta_modify_env(m.inner_mut(), |env| {
        lean_calls::lean::environment::set_exporting(env, old)
    });
    r
}

// ---------------------------------------------------------------------------------------------
// `checkPrivateInPublic` and `isInaccessiblePrivateName` (src/Lean/ResolveName.lean) at a monad
// over `CoreM`.

/// `opt.get opts` for a `Bool` option.
fn bool_option(
    opts: &lean_types::lean::data::options::Options,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    lean_calls::lean::data::options::options_get(
        lean_calls::lean::data::kv_map::INST_VALUE_BOOL
            .get()
            .clone(),
        opts,
        opt.name(),
        opt.def_value(),
    )
    .get()
}

/// `checkPrivateInPublic id`: a warning when a private declaration is accessed from the public
/// scope under `backward.privateInPublic` (and `backward.privateInPublic.warn`).
pub fn check_private_in_public<'a, H: TraceM<'a>>(h: &mut H, id: &Name) -> Result<(), Exception> {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let env = h.trace_core().with_state(|s| s.env().clone());
    let opts = h.trace_core().ctx().to_cold().options().clone();
    let warn = bool_option(&opts, lean_calls::lean::resolve_name::WARN.get());
    if env.is_exporting() && lean_calls::lean::private_name::is_private_name(id) && warn {
        let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
        let msg = MessageData::compose(
            MessageData::compose(
                s("Private declaration `"),
                lean_calls::lean::message::of_const_name(id.clone(), false),
            ),
            s(
                "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning.",
            ),
        );
        log_warning(h, msg)?;
    }
    Ok(())
}

/// `isInaccessiblePrivateName n`: a private name is inaccessible from the public scope (unless
/// `backward.privateInPublic`), and in the private scope only when it comes from another module
/// of a `module` file not imported with `import all`.
pub fn is_inaccessible_private_name<'a, H: TraceM<'a>>(
    h: &mut H,
    n: &Name,
) -> Result<bool, Exception> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    use lean_types::lean::setup::ImportApi as _;
    if !lean_calls::lean::private_name::is_private_name(n) {
        return Ok(false);
    }
    let env = h.trace_core().with_state(|s| s.env().clone());
    let opts = h.trace_core().ctx().to_cold().options().clone();
    let private_in_public = bool_option(
        &opts,
        lean_calls::lean::resolve_name::PRIVATE_IN_PUBLIC.get(),
    );
    if env.is_exporting() && !private_in_public {
        return Ok(true);
    }
    check_private_in_public(h, n)?;
    match slean_env::environment::get_module_idx_for_q(&env, n).get() {
        None => Ok(false),
        Some(idx) => {
            let header = lean_calls::lean::environment::header(&env);
            if !header.is_module() {
                return Ok(true);
            }
            let import_all = idx
                .to_u64()
                .and_then(|i| header.modules().get(i as usize).cloned())
                .is_some_and(|m| m.to_import().import_all());
            Ok(!import_all)
        }
    }
}
