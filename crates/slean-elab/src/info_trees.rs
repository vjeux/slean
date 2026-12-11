//! Port of Lean v4.36.0's `src/Lean/Elab/InfoTrees.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0; author Kim Morrison): the `#info_trees in cmd` command.

use crate::options::name_of;
use lean_obj::{LString, LeanLazy, Nat, Obj};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::command::{ContextApi, StateApi};
use lean_types::lean::elab::info_tree::types::InfoStateApi;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::message::MessageData;
use lean_types::monad::CommandM;
use lean_types::{ListApi, Option as LOption, OptionApi};

lean_obj::import! {
    /// `elabCommand stx`.
    fn elab_command(m: &mut CommandM<'_>, stx: Syntax) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_elabCommand"(stx, m..2);
    /// `logError msg` at `CommandElabM`, as compiled `elabInfoTrees` specializes it.
    fn log_error(m: &mut CommandM<'_>, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1"(msg, m..2);
    /// `logInfoAt ref msg` at `CommandElabM` (compiled `elabTimeCmd`'s specialization).
    fn log_info_at(m: &mut CommandM<'_>, r#ref: &Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_logInfoAt___at___00Lean_Elab_Time_elabTimeCmd_spec__1"(r#ref, msg, m..2);
}

static INFO_TREES_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "infoTreesCmd"]));

/// `elabInfoTrees`: `#info_trees in cmd` elaborates `cmd` and logs the info trees it left.
pub fn elab_info_trees(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    // `(command| #info_trees%$tk in $cmd)`
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), INFO_TREES_CMD.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let tk = lean_calls::init::prelude::get_arg(&stx, &Nat::from_u64(0));
    let cmd = lean_calls::init::prelude::get_arg(&stx, &Nat::from_u64(2));
    if !m.with_state(|s| s.info_state().enabled()) {
        let msg = lean_calls::lean::message::string_to_message_data(LString::new(
            "Info trees are disabled, can not use `#info_trees`.",
        ));
        log_error(m, msg)?;
        return Ok(());
    }
    elab_command(m, cmd)?;
    let info_state = m.with_state(|s| s.info_state().clone());
    let substituted = lean_calls::lean::elab::info_tree::basic::substitute_lazy(info_state);
    let trees = substituted.get().trees().clone();
    for t in lean_calls::lean::data::persistent_array::to_list(&trees).iter() {
        // `(← t.format)`, lifted from `IO` (`Command.liftIO`)
        let fmt = match lean_calls::lean::elab::info_tree::main::info_tree_format(
            t.clone(),
            LOption::none(),
        ) {
            Ok(f) => f,
            Err(ex) => {
                let r = m.ctx().r#ref().clone();
                let s = lean_calls::init::system::io_error::to_string(ex);
                return Err(Exception::error(
                    r,
                    lean_calls::lean::message::string_to_message_data(s),
                ));
            }
        };
        log_info_at(m, &tk, lean_calls::lean::message::of_format(fmt))?;
    }
    Ok(())
}
