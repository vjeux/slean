//! Port of Lean v4.36.0's `src/Lean/Elab/Time.lean` (Copyright (c) 2021 Microsoft Corporation,
//! Apache 2.0; author Sebastian Ullrich): the `#time cmd` command.

use crate::elab::options::name_of;
use lean_obj::{LString, LeanLazy, Nat, Obj};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;

lean_obj::import! {
    /// `elabCommand stx`.
    fn elab_command(m: &mut CommandM<'_>, stx: Syntax) -> Result<Obj, Exception> =
        "l_Lean_Elab_Command_elabCommand"(stx, m..2);
}

static TIME_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "timeCmd"]));

/// `elabTimeCmd`: `#time cmd` elaborates `cmd` and reports the milliseconds it took.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.timeCmd",
    decl = "Lean.Elab.Time.elabTimeCmd",
    lean_src = "Lean/Elab/Time.lean:23"
)]
#[lean_obj::lean_export("Lean.Elab.Time.elabTimeCmd", boxed)]
pub fn elab_time_cmd(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    // `(#time%$tk $stx:command)`
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), TIME_CMD.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(0));
    let cmd = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    let start = lean_types::externs::init::system::io::mono_ms_now();
    elab_command(m, cmd)?;
    let now = lean_types::externs::init::system::io::mono_ms_now();
    // `m!"time: {(← IO.monoMsNow) - start}ms"`
    let ms = lean_obj::Nat::sub(&now, &start);
    let fmt = Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(ms));
    let msg = MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new("time: ")),
            crate::data::vocab::message::message_of_format(fmt),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new("ms")),
    );
    crate::core::rt::log::log_info_at(m, &tk, msg)?;
    Ok(())
}
