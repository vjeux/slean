//! Port of Lean v4.37.0's `src/Lean/Elab/AssertExists.lean` (Copyright (c) 2022 Patrick Massot,
//! Apache 2.0): the import-path queries, the `assertExistsExt` entries and the `#import_path`,
//! `assert_not_exists`, `assert_not_imported` and `#check_assertions` elaborators.

use lean_obj::{LArray, LString, Nat};
use lean_types::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvironmentHeaderApi, LeanEnvironment, ModuleData, ModuleDataApi,
};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::setup::ImportApi;

fn name_eq(a: &Name, b: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(a, b)
}

/// `Environment.importPath env imported`: the modules between `imported` and the current module
/// on an import chain (both excluded).
#[lean_obj::lean_export("Lean.Environment.importPath", boxed)]
pub fn environment_import_path(env: &LeanEnvironment, imported: Name) -> LArray<Name> {
    let mut result: Vec<Name> = Vec::new();
    let header = crate::env::environment::header(env);
    let mod_data: Vec<ModuleData> = header.module_data().iter().cloned().collect();
    let mod_names: Vec<Name> =
        lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
            .clone()
            .iter()
            .cloned()
            .collect();
    if let Some(idx) = crate::env::environment::get_module_idx_q(env, &imported).get() {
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
#[lean_obj::lean_export("Lean.Elab.Command.importPathMessage", boxed)]
pub fn import_path_message(env: &LeanEnvironment, idx: &Nat) -> MessageData {
    let header = crate::env::environment::header(env);
    let mod_names: Vec<Name> =
        lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
            .clone()
            .iter()
            .cloned()
            .collect();
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let of_name = |n: Name| crate::data::vocab::message::message_of_name(n);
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
    /// `realizeGlobalConstNoOverloadWithInfo id expectedType?` as a `CoreM` action.
    pap fn realize_pap(id: Syntax, expected: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo___boxed" / 5;
}

fn log_info_at(m: &mut CommandM<'_>, r: Syntax, msg: MessageData) -> CommandResult<()> {
    crate::elab::log::log_info_at(m, &r, msg)
}

fn log_error_at(m: &mut CommandM<'_>, r: Syntax, msg: MessageData) -> CommandResult<()> {
    crate::elab::log::log_error_at(m, &r, msg)
}

fn log_warning_at(m: &mut CommandM<'_>, r: Syntax, msg: MessageData) -> CommandResult<()> {
    crate::elab::log::log_warning_at(m, &r, msg)
}

fn log_info(m: &mut CommandM<'_>, msg: MessageData) -> CommandResult<()> {
    crate::elab::log::log_info(m, msg)
}

fn log_warning(m: &mut CommandM<'_>, msg: MessageData) -> CommandResult<()> {
    crate::elab::log::log_warning(m, msg)
}

fn mk_const_with_level_params(
    m: &mut CommandM<'_>,
    n: Name,
) -> CommandResult<lean_types::lean::expr::Expr> {
    crate::elab::log::mk_const_with_level_params(m, &n)
}

fn env_of(m: &mut CommandM<'_>) -> LeanEnvironment {
    use lean_types::lean::elab::command::StateApi;
    m.with_state(|s| s.env().clone())
}

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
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
        EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi,
    };
    let entry = AssertExists::mk(is_decl, decl_name, module);
    let ext: PersistentEnvExtension<AssertExists, AssertExists, lean_obj::Obj> =
        lean_obj::Value::from_obj(ASSERT_EXISTS_EXT.get().clone());
    let async_mode = ext.to_env_extension().async_mode().clone();
    m.state().update(|s| {
        let env = crate::env::typed::persistent_ext_add_entry(
            ext.clone(),
            s.env().clone(),
            entry,
            &async_mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        );
        s.with_env(env)
    });
    Ok(())
}

/// `getSortedAssertExists env`: the declarations first, then the modules, each by name.
pub fn get_sorted_assert_exists(env: &LeanEnvironment) -> Vec<AssertExists> {
    use lean_types::lean::environment::{
        EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi,
    };
    use slean_rt::containers::HashSetExt;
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
    let to_s = |n: &Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    };
    crate::data::util::misc::lean_qsort(&mut v, &mut |d: &AssertExists, e: &AssertExists| {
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
    match crate::elab::command::lift_core_m(m, x.into_obj()) {
        Ok(d) => Ok(Ok(Name::from_obj(d))),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex) {
                Err(ex)
            } else {
                Ok(Err(()))
            }
        }
    }
}

/// `Declaration {c}`'s message prefix.
fn declaration(c: lean_types::lean::expr::Expr) -> MessageData {
    MessageData::compose(
        text("Declaration "),
        crate::data::vocab::message_format::of_expr_port(c),
    )
}

/// `#import_path Foo` (`elabImportPath`): the import chain that brings `Foo` into scope.
pub fn elab_import_path(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let n = crate::elab::quot::arg(stx, 1);
    let env = env_of(m);
    let Ok(decl) = realize_or_catch(m, &n)? else {
        let id = crate::elab::quot::get_id(&n);
        let msg = MessageData::compose(
            MessageData::compose(
                text("Declaration '"),
                crate::data::vocab::message::message_of_name(id),
            ),
            text("' is not in scope."),
        );
        log_info_at(m, n, msg)?;
        return Ok(());
    };
    let c = mk_const_with_level_params(m, decl.clone())?;
    let msg = match crate::env::environment::get_module_idx_for_q(&env, &decl).get() {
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
    let args = crate::elab::quot::args(&crate::elab::quot::arg(stx, 1));
    for n in args.iter() {
        let Ok(decl) = realize_or_catch(m, n)? else {
            let module = crate::elab::command::get_main_module(m)?;
            let id = crate::elab::quot::get_id(n);
            add_assert_exists_entry(m, true, id, module)?;
            continue;
        };
        let c = mk_const_with_level_params(m, decl.clone())?;
        let msg = match crate::env::environment::get_module_idx_for_q(&env, &decl).get() {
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
    let args = crate::elab::quot::args(&crate::elab::quot::arg(stx, 1));
    for id in args.iter() {
        let name = crate::elab::quot::get_id(id);
        match crate::env::environment::get_module_idx_q(&env, &name).get() {
            Some(idx) => {
                let msg = MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text("the module '"),
                            crate::data::vocab::message_format::of_syntax(id.clone()),
                        ),
                        text("' is (transitively) imported via\n"),
                    ),
                    import_path_message(&env, idx),
                );
                log_warning_at(m, id.clone(), msg)?;
            }
            None => {
                let module = crate::elab::command::get_main_module(m)?;
                add_assert_exists_entry(m, false, name, module)?;
            }
        }
    }
    Ok(())
}

/// `#check_assertions` / `#check_assertions!` (`elabCheckAssertions`): the asserted declarations and
/// modules, and whether each exists by now.
pub fn elab_check_assertions(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let tk = crate::elab::quot::arg(stx, 1);
    let tk_none = crate::elab::quot::is_none(&tk);
    let env = env_of(m);
    let entries = get_sorted_assert_exists(&env);
    if entries.is_empty() && tk_none {
        log_info(
            m,
            crate::core::rt::message::of_text_string(LString::new("No assertions made.")),
        )?;
        return Ok(());
    }
    let all_mods = crate::env::environment::all_imported_module_names(&env);
    let check = || {
        text(
            crate::lean_globals::lean::util::trace::CHECK_EMOJI
                .get()
                .as_str(),
        )
    };
    let cross = || {
        text(
            crate::lean_globals::lean::util::trace::CROSS_EMOJI
                .get()
                .as_str(),
        )
    };
    let mut msgs: Vec<MessageData> = vec![text("")];
    let mut all_exist = true;
    for d in &entries {
        let ty = if d.is_decl() { "declaration" } else { "module" };
        let cond = if d.is_decl() {
            crate::env::environment::contains(env.clone(), d.given_name().clone(), true)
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
                                    crate::data::vocab::message::message_of_name(
                                        d.given_name().clone(),
                                    ),
                                ),
                                text("' ("),
                            ),
                            text(ty),
                        ),
                        text(") asserted in '"),
                    ),
                    crate::data::vocab::message::message_of_name(d.mod_name().clone()),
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
    let msg = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(msgs),
        crate::core::rt::message::of_text_string(LString::new("\n")),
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
#[lean_obj::lean_export("Lean.Elab.Command.addAssertExistsEntry", boxed, red_arg(x0, x1, x2, x4 borrowed, void), red_arg_boxed)]
pub fn entry_add_assert_exists_entry(
    m: &mut CommandM<'_>,
    is_decl: bool,
    decl_name: Name,
    module: Name,
) -> CommandResult<()> {
    add_assert_exists_entry(m, is_decl, decl_name, module)
}

/// `getSortedAssertExists env`.
#[lean_obj::lean_export("Lean.Elab.Command.getSortedAssertExists")]
pub fn entry_get_sorted_assert_exists(env: LeanEnvironment) -> LArray<AssertExists> {
    LArray::from_vec(get_sorted_assert_exists(&env))
}

/// `#import_path Foo` prints the transitive import chain that brings the declaration `Foo`
/// into the current file's scope.
///
/// This is useful for understanding why a particular declaration is available,
/// especially when debugging unexpected dependencies.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.importPath",
    decl = "Lean.Elab.Command.elabImportPath",
    lean_src = "Lean/Elab/AssertExists.lean:101",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabImportPath", boxed)]
pub fn entry_elab_import_path(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_import_path(m, stx)
}

/// `assert_not_exists d₁ d₂ ... dₙ` is a command that asserts that the declarations named
/// `d₁ d₂ ... dₙ` *do not exist* in the current import scope.
///
/// Be careful to use names (e.g. `Rat`) rather than notations (e.g. `ℚ`).
///
/// It may be used (sparingly!) to enforce plans that certain files are independent of each other.
///
/// If you encounter an error on an `assert_not_exists` command while developing a library,
/// it is probably because you have introduced new import dependencies to a file.
/// In this case, you should refactor your work
/// (for example by creating new files rather than adding imports to existing files).
/// You should *not* delete the `assert_not_exists` statement without careful discussion ahead of time.
///
/// `assert_not_exists` statements should generally live at the top of the file, after the module doc.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.assertNotExists",
    decl = "Lean.Elab.Command.elabAssertNotExists",
    lean_src = "Lean/Elab/AssertExists.lean:133",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabAssertNotExists", boxed)]
pub fn entry_elab_assert_not_exists(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_assert_not_exists(m, stx)
}

/// `assert_not_imported m₁ m₂ ... mₙ` checks that each one of the modules `m₁ m₂ ... mₙ` is not
/// among the transitive imports of the current file.
///
/// The command does not currently check whether the modules `m₁ m₂ ... mₙ` actually exist.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.assertNotImported",
    decl = "Lean.Elab.Command.elabAssertNotImported",
    lean_src = "Lean/Elab/AssertExists.lean:158",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabAssertNotImported", boxed)]
pub fn entry_elab_assert_not_imported(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_assert_not_imported(m, stx)
}

/// `#check_assertions` retrieves all declarations and all imports that were declared
/// not to exist so far (including in transitively imported files) and reports their current
/// status:
/// * ✓ means the declaration or import exists,
/// * × means the declaration or import does not exist.
///
/// This means that the expectation is that all checks *succeed* by the time `#check_assertions`
/// is used, typically once all of the library has been built.
///
/// If all declarations and imports are available when `#check_assertions` is used,
/// then the command logs an info message. Otherwise, it emits a warning.
///
/// The variant `#check_assertions!` only prints declarations/imports that are not present in the
/// environment. In particular, it is silent if everything is imported, making it useful for testing.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.checkAssertions",
    decl = "Lean.Elab.Command.elabCheckAssertions",
    lean_src = "Lean/Elab/AssertExists.lean:183",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabCheckAssertions", boxed)]
pub fn entry_elab_check_assertions(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    elab_check_assertions(m, stx)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "assert_exists/derived.rs"]
pub mod derived;
