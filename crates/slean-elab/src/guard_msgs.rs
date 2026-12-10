//! Port of `Lean/Elab/GuardMsgs.lean`: the message rendering and whitespace handling of
//! `#guard_msgs` (the command itself stays compiled).

use lean_obj::{LString, Nat};
use lean_types::lean::data::position::PositionApi;
use lean_types::lean::elab::guard_msgs::{MessageOrdering, WhitespaceMode};
use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageData, MessageSeverity};
use lean_types::{List, ListApi, Option as LOption, OptionApi};

/// `messageToString msg reportPos?`: `severity: text`, prefixed by the range relative to line
/// `reportPos?` when given, ending in a newline.
pub fn message_to_string(msg: BaseMessage<MessageData>, report_pos_q: &LOption<Nat>) -> LString {
    let mut s = lean_calls::lean::message::message_data_to_string(msg.data().clone())
        .as_str()
        .to_string();
    if !msg.caption().as_str().is_empty() {
        s = format!("{}:\n{}", msg.caption().as_str(), s);
    }
    if !s.starts_with('\n') {
        s = format!(" {s}");
    }
    if lean_calls::lean::message::message_is_trace(&msg) {
        s = format!("trace:{s}");
    } else {
        let prefix = match msg.severity() {
            MessageSeverity::Information => "info:",
            MessageSeverity::Warning => "warning:",
            MessageSeverity::Error => "error:",
        };
        s = format!("{prefix}{s}");
    }
    if let Some(line) = report_pos_q.get() {
        let show_rel_pos = |line: &Nat, pos: &lean_types::lean::data::position::Position| {
            format!("+{}:{}", pos.line().sub(line), pos.column())
        };
        let show_end_pos = match msg.end_pos().get() {
            None => "*".to_string(),
            Some(end_pos) => {
                if end_pos.line() == msg.pos().line() {
                    format!("{}", end_pos.column())
                } else {
                    show_rel_pos(line, end_pos)
                }
            }
        };
        s = format!(
            "@ {}...{}\n{}",
            show_rel_pos(line, msg.pos()),
            show_end_pos,
            s
        );
    }
    if s.is_empty() || !s.ends_with('\n') {
        s.push('\n');
    }
    LString::new(&s)
}

/// `revealTrailingWhitespace s`: `⏎` marks trailing whitespace (and an existing trailing `⏎`).
pub fn reveal_trailing_whitespace(s: LString) -> LString {
    let r = s
        .as_str()
        .replace("⏎\n", "⏎⏎\n")
        .replace("\t\n", "\t⏎\n")
        .replace(" \n", " ⏎\n");
    LString::new(&r)
}

/// `removeTrailingWhitespaceMarker s`: the inverse of `revealTrailingWhitespace`.
pub fn remove_trailing_whitespace_marker(s: LString) -> LString {
    LString::new(&s.as_str().replace("⏎\n", "\n"))
}

/// `Char.isWhitespace`.
fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// `WhitespaceMode.apply mode s`: exact, newlines as spaces, or whitespace runs collapsed.
pub fn whitespace_mode_apply(mode: WhitespaceMode, s: LString) -> LString {
    match mode {
        WhitespaceMode::Exact => s,
        WhitespaceMode::Normalized => LString::new(&s.as_str().replace('\n', " ")),
        WhitespaceMode::Lax => {
            let parts: Vec<&str> = s
                .as_str()
                .split(is_whitespace)
                .filter(|p| !p.is_empty())
                .collect();
            LString::new(&parts.join(" "))
        }
    }
}

/// `MessageOrdering.apply mode msgs`: as produced, or sorted.
pub fn message_ordering_apply(mode: MessageOrdering, msgs: List<LString>) -> List<LString> {
    match mode {
        MessageOrdering::Exact => msgs,
        MessageOrdering::Sorted => {
            let mut v: Vec<LString> = msgs.iter().cloned().collect();
            v.sort_by(|a, b| a.as_str().cmp(b.as_str()));
            List::from_vec(v)
        }
    }
}
