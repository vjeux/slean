//! Linter helpers the tactic ports share (`src/Lean/Linter/Init.lean`, `src/Lean/Message.lean`,
//! Copyright Lean FRO, LLC and Microsoft Corporation, Apache 2.0): `Linter.logLint` and
//! `getLinterOptions` at any handle with a `TraceM` view, and `MessageData.note`. Logging itself
//! is runtime's `slean_core::rt::log`.

use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use slean_core::rt::trace::TraceM;

type Res<T> = Result<T, Exception>;

/// `Linter.logLint linterOption stx msg` (`Lean/Linter/Init.lean`): a warning at `stx`, from the
/// syntax, tagged with the option's name and as a linter message, ending with how to disable it.
pub fn log_lint<'a, H: TraceM<'a>>(
    h: &mut H,
    option_name: &Name,
    stx: &Syntax,
    msg: MessageData,
) -> Res<()> {
    use lean_types::lean::message::MessageDataApi as _;
    use slean_core::rt::message::{of_name, of_str};
    // `m!"This linter can be disabled with `set_option {linterOption.name} false`"`
    let disable = slean_data::vocab::message::message_note(MessageData::compose(
        MessageData::compose(
            of_str("This linter can be disabled with `set_option "),
            of_name(option_name),
        ),
        of_str(" false`"),
    ));
    // `m!"{msg}{disable}"`
    let body = MessageData::compose(msg, disable);
    let tagged = MessageData::tagged(
        option_name.clone(),
        MessageData::tagged(slean_elab::linter::init::linter_message_tag(), body),
    );
    slean_core::rt::log::log_warning_at(
        h,
        stx,
        MessageData::of_originating_syntax(stx.clone(), tagged),
    )
}

/// `Linter.getLinterOptions` at any monad over `MetaM`: the core options with the environment's
/// linter sets.
pub fn get_linter_options(
    m: &lean_types::monad::MetaM<'_>,
) -> lean_types::lean::linter::init::LinterOptions {
    use slean_core::rt::core_m::CoreOps as _;
    let core = m.inner();
    slean_elab::linter::sets::to_linter_options(&core.env(), core.options().clone())
}
