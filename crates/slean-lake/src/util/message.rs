//! Port of Lake's `Lake.Util.Message` (`src/lake/Lake/Util/Message.lean`): the printed form of a
//! message. Building messages from parser errors and exceptions, and rendering a message's data
//! (`mkMessageString`, `mkMessageLogString`), are the original's. Lake code is not under a
//! heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::lean::data::position::Position;
use lean_types::lean::message::MessageSeverity;

/// `Lake.mkMessageStringCore severity fileName caption body pos endPos? infoWithPos`: the body
/// under its caption, after `file:line:col: <severity>: ` (information only with
/// `infoWithPos`), ending in a newline.
pub fn mk_message_string_core(
    severity: MessageSeverity,
    file_name: LString,
    caption: LString,
    body: LString,
    pos: Position,
    end_pos: LOption<Position>,
    info_with_pos: bool,
) -> LString {
    let mut s = body.as_str().to_string();
    if !caption.as_str().is_empty() {
        s = format!("{}:\n{s}", caption.as_str());
    }
    let kind = match severity {
        MessageSeverity::Information => info_with_pos.then_some("info: "),
        MessageSeverity::Warning => Some("warning: "),
        MessageSeverity::Error => Some("error: "),
    };
    if let Some(kind) = kind {
        let head = lean_calls::lean::message::mk_error_string_with_pos(
            file_name,
            pos,
            &LString::new(kind),
            end_pos,
            &LOption::none(),
            LOption::none(),
        );
        s = format!("{}{s}", head.as_str());
    }
    if !s.ends_with('\n') {
        s.push('\n');
    }
    LString::new(&s)
}
