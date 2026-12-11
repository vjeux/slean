//! Port of Lean v4.36.0's `src/Lean/Elab/AssertExists.lean` (Copyright (c) 2022 Patrick Massot,
//! Apache 2.0): the import-path queries, the `assertExistsExt` entries and the `#import_path`,
//! `assert_not_exists`, `assert_not_imported` and `#check_assertions` elaborators.

use lean_obj::{LArray, LString, Nat};
use lean_types::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{
    EnvironmentHeaderApi, LeanEnvironment, ModuleData, ModuleDataApi,
};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::setup::ImportApi;

fn name_eq(a: &Name, b: &Name) -> bool {
    lean_calls::init::prelude::name_beq(a, b)
}

/// `Environment.importPath env imported`: the modules between `imported` and the current module
/// on an import chain (both excluded).
pub fn environment_import_path(env: &LeanEnvironment, imported: Name) -> LArray<Name> {
    let mut result: Vec<Name> = Vec::new();
    let header = lean_calls::lean::environment::header(env);
    let mod_data: Vec<ModuleData> = header.module_data().iter().cloned().collect();
    let mod_names: Vec<Name> = header.module_names().iter().cloned().collect();
    if let Some(idx) = lean_calls::lean::environment::get_module_idx_q(env, &imported).get() {
        let mut target = imported.clone();
        let start = idx.to_u64().map(|i| i as usize + 1).unwrap_or(usize::MAX);
        for i in start..mod_data.len() {
            if mod_data[i]
                .imports()
                .iter()
                .any(|imp| name_eq(imp.module(), &target))
            {
                // `modNames[i]!`
                let n = mod_names
                    .get(i)
                    .cloned()
                    .unwrap_or_else(<Name as lean_types::init::prelude::NameApi>::anonymous);
                target = n.clone();
                result.push(n);
            }
        }
    }
    LArray::from_vec(result)
}

/// `importPathMessage env idx`: the import chain from module `idx` to the current file.
pub fn import_path_message(env: &LeanEnvironment, idx: &Nat) -> MessageData {
    let header = lean_calls::lean::environment::header(env);
    let mod_names: Vec<Name> = header.module_names().iter().cloned().collect();
    let text = |s: &str| lean_calls::lean::message::string_to_message_data(LString::new(s));
    let of_name = |n: Name| lean_calls::lean::message::of_name(n);
    // `modNames[idx]!`
    let n = idx
        .to_u64()
        .and_then(|i| mod_names.get(i as usize).cloned())
        .unwrap_or_else(<Name as lean_types::init::prelude::NameApi>::anonymous);
    let mut msg = MessageData::compose(of_name(n.clone()), text(","));
    for m in environment_import_path(env, n).iter() {
        let line = MessageData::compose(
            MessageData::compose(text("\n  which is imported by "), of_name(m.clone())),
            text(","),
        );
        msg = MessageData::compose(msg, line);
    }
    MessageData::compose(msg, text("\n  which is imported by this file."))
}

// ---------------------------------------------------------------------------------------------
// The extension's entries and the commands

use lean_types::init::prelude::{NameApi, Syntax};
use lean_types::lean::elab::assert_exists::{AssertExists, AssertExistsApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type CommandResult<T> = Result<T, Exception>;

lean_obj::global! {
    /// `assertExistsExt`.
    pub static ASSERT_EXISTS_EXT: lean_obj::Obj = "l_Lean_Elab_Command_assertExistsExt";
}

lean_obj::import! {
    /// `SimplePersistentEnvExtension.getState` (its type arguments erased).
    fn simple_get_state(inst: lean_obj::Obj, ext: &lean_obj::Obj, env: LeanEnvironment, async_mode: &lean_obj::Obj, async_decl: lean_obj::Obj) -> lean_obj::Obj =
        "l_Lean_SimplePersistentEnvExtension_getState___redArg";
    /// `logInfoAt ref msg` at `CommandElabM`, as compiled `elabImportPath` specializes it.
    fn log_info_at(m: &mut CommandM<'_>, r: Syntax, msg: MessageData) -> CommandResult<lean_obj::Obj> =
        "l_Lean_logInfoAt___at___00Lean_Elab_Command_elabImportPath_spec__1"(r, msg, m..2);
    /// `logErrorAt ref msg`, as compiled `elabAssertNotExists` specializes it.
    fn log_error_at(m: &mut CommandM<'_>, r: Syntax, msg: MessageData) -> CommandResult<lean_obj::Obj> =
        "l_Lean_logErrorAt___at___00Lean_Elab_Command_elabAssertNotExists_spec__0"(r, msg, m..2);
    /// `logWarningAt ref msg`, as compiled `elabAssertNotImported` specializes it.
    fn log_warning_at(m: &mut CommandM<'_>, r: Syntax, msg: MessageData) -> CommandResult<lean_obj::Obj> =
        "l_Lean_logWarningAt___at___00Lean_Elab_Command_elabAssertNotImported_spec__0"(r, msg, m..2);
    /// `logInfo msg`, as compiled `elabCheckAssertions` specializes it.
    fn log_info(m: &mut CommandM<'_>, msg: MessageData) -> CommandResult<lean_obj::Obj> =
        "l_Lean_logInfo___at___00Lean_Elab_Command_elabCheckAssertions_spec__3"(msg, m..2);
    /// `logWarning msg`, as compiled `elabCheckAssertions` specializes it.
    fn log_warning(m: &mut CommandM<'_>, msg: MessageData) -> CommandResult<lean_obj::Obj> =
        "l_Lean_logWarning___at___00Lean_Elab_Command_elabCheckAssertions_spec__2"(msg, m..2);
    /// `mkConstWithLevelParams decl`, as compiled `elabImportPath` specializes it.
    fn mk_const_with_level_params(m: &mut CommandM<'_>, n: Name) -> CommandResult<lean_types::lean::expr::Expr> =
        "l_Lean_mkConstWithLevelParams___at___00Lean_Elab_Command_elabImportPath_spec__0"(n, m..2);
    /// `realizeGlobalConstNoOverloadWithInfo id expectedType?` as a `CoreM` action.
    pap fn realize_pap(id: Syntax, expected: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo___boxed" / 5;
}

fn env_of(m: &mut CommandM<'_>) -> LeanEnvironment {
    use lean_types::lean::elab::command::StateApi;
    m.with_state(|s| s.env().clone())
}

fn text(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

/// `addAssertExistsEntry isDecl declName mod`: the assertion recorded in `assertExistsExt`.
pub fn add_assert_exists_entry(
    m: &mut CommandM<'_>,
    is_decl: bool,
    decl_name: Name,
    module: Name,
) -> CommandResult<()> {
    use lean_types::lean::elab::command::StateApi;
    use lean_types::lean::environment::{
        EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi, WriteLog, WriteLogApi,
    };
    let entry = AssertExists::mk(is_decl, decl_name, module);
    let ext: PersistentEnvExtension<AssertExists, AssertExists, lean_obj::Obj> =
        lean_obj::Value::from_obj(ASSERT_EXISTS_EXT.get().clone());
    let async_mode = ext.to_env_extension().async_mode().clone();
    m.state().update(|s| {
        let env = lean_calls::lean::environment::add_entry(
            ext.clone(),
            s.env().clone(),
            entry,
            &async_mode,
            Name::anonymous(),
            WriteLog::missing(),
        );
        s.with_env(env)
    });
    Ok(())
}

/// `getSortedAssertExists env`: the declarations first, then the modules, each by name.
pub fn get_sorted_assert_exists(env: &LeanEnvironment) -> Vec<AssertExists> {
    use lean_containers::HashSetExt;
    use lean_types::lean::environment::{
        EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi,
    };
    let ext: PersistentEnvExtension<AssertExists, AssertExists, lean_obj::Obj> =
        lean_obj::Value::from_obj(ASSERT_EXISTS_EXT.get().clone());
    let empty: lean_types::lean_std::data::hash_set::basic::HashSet<AssertExists> =
        HashSetExt::empty();
    let state = simple_get_state(
        lean_obj::Value::into_obj(empty),
        ASSERT_EXISTS_EXT.get(),
        env.clone(),
        ext.to_env_extension().async_mode().obj(),
        lean_obj::Value::into_obj(Name::anonymous()),
    );
    let set: lean_types::lean_std::data::hash_set::basic::HashSet<AssertExists> =
        lean_obj::Value::from_obj(state);
    let mut v: Vec<AssertExists> = set.fold(Vec::new(), |mut v, k| {
        v.push(k.clone());
        v
    });
    let to_s = |n: &Name| lean_calls::init::data::to_string::name::to_string(n.clone(), true);
    slean_data::util::misc::lean_qsort(&mut v, &mut |d: &AssertExists, e: &AssertExists| {
        (!e.is_decl() && d.is_decl())
            || (e.is_decl() == d.is_decl()
                && to_s(d.given_name()).as_str() < to_s(e.given_name()).as_str())
    });
    v
}

/// `try liftCoreM <| realizeGlobalConstNoOverloadWithInfo id catch …`: the declaration `id` names,
/// or the exception (`Command.tryCatch` rethrows interrupts).
fn realize_or_catch(m: &mut CommandM<'_>, id: &Syntax) -> CommandResult<Result<Name, ()>> {
    use lean_obj::Value as _;
    let x = realize_pap(
        id.clone(),
        lean_types::Option::<lean_types::lean::expr::Expr>::none().into_obj(),
    );
    match crate::command::lift_core_m(m, x.into_obj()) {
        Ok(d) => Ok(Ok(Name::from_obj(d))),
        Err(ex) => {
            if lean_calls::lean::exception::is_interrupt(&ex) {
                Err(ex)
            } else {
                Ok(Err(()))
            }
        }
    }
}

/// `Declaration {c}`'s message prefix.
fn declaration(c: lean_types::lean::expr::Expr) -> MessageData {
    MessageData::compose(text("Declaration "), lean_calls::lean::message::of_expr(c))
}

/// `#import_path Foo` (`elabImportPath`): the import chain that brings `Foo` into scope.
pub fn elab_import_path(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let n = crate::quot::arg(stx, 1);
    let env = env_of(m);
    let Ok(decl) = realize_or_catch(m, &n)? else {
        let id = crate::quot::get_id(&n);
        let msg = MessageData::compose(
            MessageData::compose(
                text("Declaration '"),
                lean_calls::lean::message::of_name(id),
            ),
            text("' is not in scope."),
        );
        log_info_at(m, n, msg)?;
        return Ok(());
    };
    let c = mk_const_with_level_params(m, decl.clone())?;
    let msg = match lean_calls::lean::environment::get_module_idx_for_q(&env, &decl).get() {
        Some(idx) => MessageData::compose(
            MessageData::compose(declaration(c), text(" is imported via\n")),
            import_path_message(&env, idx),
        ),
        None => MessageData::compose(declaration(c), text(" is defined in this file.")),
    };
    log_info_at(m, n, msg)?;
    Ok(())
}

/// `assert_not_exists d₁ … dₙ` (`elabAssertNotExists`): an error for each declaration in scope,
/// an assertion recorded for each one that is not.
pub fn elab_assert_not_exists(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let env = env_of(m);
    let args = crate::quot::args(&crate::quot::arg(stx, 1));
    for n in args.iter() {
        let Ok(decl) = realize_or_catch(m, n)? else {
            let module = crate::command::get_main_module(m)?;
            let id = crate::quot::get_id(n);
            add_assert_exists_entry(m, true, id, module)?;
            continue;
        };
        let c = mk_const_with_level_params(m, decl.clone())?;
        let msg = match lean_calls::lean::environment::get_module_idx_for_q(&env, &decl).get() {
            Some(idx) => MessageData::compose(
                MessageData::compose(
                    declaration(c),
                    text(" is not allowed to be imported by this file.\nIt is defined in "),
                ),
                import_path_message(&env, idx),
            ),
            None => MessageData::compose(declaration(c), text(" is defined in this file.")),
        };
        let msg = MessageData::compose(
            msg,
            text(
                "\n\nThese invariants are maintained by `assert_not_exists` statements, and exist in order to ensure that \"complicated\" parts of the library are not accidentally introduced as dependencies of \"simple\" parts of the library.",
            ),
        );
        log_error_at(m, n.clone(), msg)?;
    }
    Ok(())
}

/// `assert_not_imported m₁ … mₙ` (`elabAssertNotImported`): a warning for each module imported,
/// an assertion recorded for each one that is not.
pub fn elab_assert_not_imported(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let env = env_of(m);
    let args = crate::quot::args(&crate::quot::arg(stx, 1));
    for id in args.iter() {
        let name = crate::quot::get_id(id);
        match lean_calls::lean::environment::get_module_idx_q(&env, &name).get() {
            Some(idx) => {
                let msg = MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text("the module '"),
                            lean_calls::lean::message::of_syntax(id.clone()),
                        ),
                        text("' is (transitively) imported via\n"),
                    ),
                    import_path_message(&env, idx),
                );
                log_warning_at(m, id.clone(), msg)?;
            }
            None => {
                let module = crate::command::get_main_module(m)?;
                add_assert_exists_entry(m, false, name, module)?;
            }
        }
    }
    Ok(())
}

/// `#check_assertions` / `#check_assertions!` (`elabCheckAssertions`): the asserted declarations and
/// modules, and whether each exists by now.
pub fn elab_check_assertions(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let tk = crate::quot::arg(stx, 1);
    let tk_none = crate::quot::is_none(&tk);
    let env = env_of(m);
    let entries = get_sorted_assert_exists(&env);
    if entries.is_empty() && tk_none {
        log_info(
            m,
            slean_core::rt::message::of_text_string(LString::new("No assertions made.")),
        )?;
        return Ok(());
    }
    let all_mods = lean_calls::lean::environment::all_imported_module_names(&env);
    let check = || text(lean_calls::lean::util::trace::CHECK_EMOJI.get().as_str());
    let cross = || text(lean_calls::lean::util::trace::CROSS_EMOJI.get().as_str());
    let mut msgs: Vec<MessageData> = vec![text("")];
    let mut all_exist = true;
    for d in &entries {
        let ty = if d.is_decl() { "declaration" } else { "module" };
        let cond = if d.is_decl() {
            lean_calls::lean::environment::contains(env.clone(), d.given_name().clone(), true)
        } else {
            all_mods.iter().any(|n| name_eq(n, d.given_name()))
        };
        let outcome = if cond { check() } else { cross() };
        all_exist = all_exist && cond;
        if tk_none || !cond {
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(
                                MessageData::compose(
                                    MessageData::compose(outcome, text(" '")),
                                    lean_calls::lean::message::of_name(d.given_name().clone()),
                                ),
                                text("' ("),
                            ),
                            text(ty),
                        ),
                        text(") asserted in '"),
                    ),
                    lean_calls::lean::message::of_name(d.mod_name().clone()),
                ),
                text("'."),
            );
            msgs.push(msg);
        }
    }
    msgs.push(text("---"));
    msgs.push(MessageData::compose(
        check(),
        text(" means the declaration or import exists."),
    ));
    msgs.push(MessageData::compose(
        cross(),
        text(" means the declaration or import does not exist."),
    ));
    let msg = lean_calls::lean::message::join_sep(
        lean_types::List::from_vec(msgs),
        slean_core::rt::message::of_text_string(LString::new("\n")),
    );
    if all_exist && tk_none {
        log_info(m, msg.clone())?;
    }
    if !all_exist {
        log_warning(m, msg)?;
    }
    Ok(())
}

// ----- Entries

/// `addAssertExistsEntry isDecl declName mod`.
pub fn entry_add_assert_exists_entry(
    m: &mut CommandM<'_>,
    is_decl: bool,
    decl_name: Name,
    module: Name,
) -> CommandResult<()> {
    add_assert_exists_entry(m, is_decl, decl_name, module)
}

/// `getSortedAssertExists env`.
pub fn entry_get_sorted_assert_exists(env: LeanEnvironment) -> LArray<AssertExists> {
    LArray::from_vec(get_sorted_assert_exists(&env))
}

/// `elabImportPath`.
pub fn entry_elab_import_path(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_import_path(m, stx)
}

/// `elabAssertNotExists`.
pub fn entry_elab_assert_not_exists(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_assert_not_exists(m, stx)
}

/// `elabAssertNotImported`.
pub fn entry_elab_assert_not_imported(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_assert_not_imported(m, stx)
}

/// `elabCheckAssertions`.
pub fn entry_elab_check_assertions(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_check_assertions(m, stx)
}
