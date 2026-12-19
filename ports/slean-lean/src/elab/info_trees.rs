//! Port of Lean v4.36.0's `src/Lean/Elab/InfoTrees.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0; author Kim Morrison): the `#info_trees in cmd` command.

use crate::elab::options::name_of;
use lean_obj::{LString, LeanLazy, Nat, Obj};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::command::{ContextApi, StateApi};
use lean_types::lean::elab::info_tree::types::InfoStateApi;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::monad::CommandM;
use lean_types::{ListApi, Option as LOption, OptionApi};

lean_obj::import! {
    /// `elabCommand stx`.
    fn elab_command(m: &mut CommandM<'_>, stx: Syntax) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_elabCommand"(stx, m..2);
}

static INFO_TREES_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "infoTreesCmd"]));

/// `elabInfoTrees`: `#info_trees in cmd` elaborates `cmd` and logs the info trees it left.
#[lean_obj::builtin_command_elab(
    "Lean.infoTreesCmd",
    decl = "Lean.Elab.Tactic.InfoTrees.elabInfoTrees",
    lean_src = "Lean/Elab/InfoTrees.lean:18"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.InfoTrees.elabInfoTrees", boxed)]
pub fn elab_info_trees(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    // `(command| #info_trees%$tk in $cmd)`
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), INFO_TREES_CMD.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(0));
    let cmd = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(2));
    // spec 023 FR8: `#info_trees` always records full info trees; if batch elision auto-disabled
    // `infoState.enabled` for this command, restore it here (explicit `withEnableInfoTree false`
    // still logs the disabled error).
    let _full_guard = crate::elab::info_tree::batch::enter_full_info();
    let reenabled = if !m.with_state(|s| s.info_state().enabled()) {
        if crate::elab::info_tree::batch::is_auto_elided() {
            crate::elab::info_tree::main::enable_info_tree(m, true);
            true
        } else {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                LString::new("Info trees are disabled, can not use `#info_trees`."),
            );
            crate::core::rt::log::log_error(m, msg)?;
            return Ok(());
        }
    } else {
        false
    };
    let res = (|| -> Result<(), Exception> {
        elab_command(m, cmd)?;
        let info_state = m.with_state(|s| s.info_state().clone());
        let substituted = crate::elab::info_tree::basic::info_state_substitute_lazy(info_state);
        let trees = substituted.get().trees().clone();
        for t in crate::data::data::persistent_array::to_list(&trees).iter() {
            // `(← t.format)`, lifted from `IO` (`Command.liftIO`)
            let fmt = match crate::elab::info_tree::main::info_tree_format(
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(t.clone())),
                LOption::none(),
            ) {
                Ok(f) => f,
                Err(ex) => {
                    let r = m.ctx().r#ref().clone();
                    let s = slean_init::system::init::system::io_error::to_string(ex);
                    return Err(Exception::error(
                        r,
                        crate::data::vocab::message_format::string_to_message_data_port(s),
                    ));
                }
            };
            crate::core::rt::log::log_info_at(
                m,
                &tk,
                crate::data::vocab::message::message_of_format(fmt),
            )?;
        }
        Ok(())
    })();
    if reenabled {
        crate::elab::info_tree::main::enable_info_tree(m, false);
    }
    res
}
