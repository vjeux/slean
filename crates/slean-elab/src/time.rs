//! Port of Lean v4.36.0's `src/Lean/Elab/Time.lean` (Copyright (c) 2021 Microsoft Corporation,
//! Apache 2.0; author Sebastian Ullrich): the `#time cmd` command.

use crate::options::name_of;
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
    /// `logInfoAt ref msg` at `CommandElabM`, as compiled `elabTimeCmd` specializes it.
    fn log_info_at(m: &mut CommandM<'_>, r#ref: &Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_logInfoAt___at___00Lean_Elab_Time_elabTimeCmd_spec__1"(r#ref, msg, m..2);
}

static TIME_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "timeCmd"]));

/// `elabTimeCmd`: `#time cmd` elaborates `cmd` and reports the milliseconds it took.
pub fn elab_time_cmd(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    // `(#time%$tk $stx:command)`
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), TIME_CMD.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let tk = lean_calls::init::prelude::get_arg(&stx, &Nat::from_u64(0));
    let cmd = lean_calls::init::prelude::get_arg(&stx, &Nat::from_u64(1));
    let start = lean_calls::init::system::io::mono_ms_now();
    elab_command(m, cmd)?;
    let now = lean_calls::init::system::io::mono_ms_now();
    // `m!"time: {(← IO.monoMsNow) - start}ms"`
    let ms = lean_obj::Nat::sub(&now, &start);
    let fmt = Format::text(lean_calls::init::data::repr::repr_fast(ms));
    let msg = MessageData::compose(
        MessageData::compose(
            lean_calls::lean::message::string_to_message_data(LString::new("time: ")),
            lean_calls::lean::message::of_format(fmt),
        ),
        lean_calls::lean::message::string_to_message_data(LString::new("ms")),
    );
    log_info_at(m, &tk, msg)?;
    Ok(())
}
