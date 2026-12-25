//! Port of Lake's `Lake.Util.Message` (`src/lake/Lake/Util/Message.lean`): messages built from
//! parser errors and exceptions, and their printed form. Lake code is not under a heartbeat
//! budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use lean_types::lean::data::position::Position;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageSeverity;
use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageData, MessageLog};
use lean_types::lean::parser::types::{
    Error as ParserError, InputContext, InputContextApi, ParserState, ParserStateApi,
};

/// A `Message` (`BaseMessage MessageData`).
type Message = BaseMessage<MessageData>;

/// `Lake.mkParserErrorMessage ictx s e`: the parser error at the state's position, its full
/// range kept.
#[lean_obj::lean_export("Lake.mkParserErrorMessage", boxed)]
pub fn mk_parser_error_message(ictx: InputContext, s: &ParserState, e: ParserError) -> Message {
    let pos = slean_lean::data::data::position::to_position(ictx.file_map().clone(), s.pos());
    let text = slean_lean::parser::safe::entries::error_to_string(e);
    Message::mk(
        ictx.file_name().clone(),
        pos,
        LOption::none(),
        true,
        MessageSeverity::Error,
        false,
        LString::new(""),
        slean_lean::core::rt::message::of_format(Format::text(text)),
    )
}

/// `Lake.mkExceptionMessage ictx e`: the exception's message at its reference's range (the
/// start of the input without a position).
#[lean_obj::lean_export("Lake.mkExceptionMessage")]
pub fn mk_exception_message(ictx: InputContext, e: Exception) -> Message {
    let r = slean_lean::env::exception::get_ref(&e);
    let fmap = ictx.file_map();
    let start = match slean_init::core_data::init::prelude::syntax_get_pos_q(&r, false).get() {
        Some(p) => p.clone(),
        None => PosRaw::mk(lean_obj::Nat::from_u64(0)),
    };
    let pos = slean_lean::data::data::position::to_position(fmap.clone(), &start);
    let end_pos = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(&r, false)
        .get()
        .map(|p| slean_lean::data::data::position::to_position(fmap.clone(), p));
    Message::mk(
        ictx.file_name().clone(),
        pos,
        LOption::from_option(end_pos),
        false,
        MessageSeverity::Error,
        false,
        LString::new(""),
        slean_lean::env::exception::to_message_data(e),
    )
}

/// `Lake.mkMessageNoPos ictx data severity`: the message at the start of the input.
#[lean_obj::lean_export("Lake.mkMessageNoPos", boxed, repr(x2 = u8))]
pub fn mk_message_no_pos(
    ictx: InputContext,
    data: MessageData,
    severity: MessageSeverity,
) -> Message {
    let start = PosRaw::mk(lean_obj::Nat::from_u64(0));
    let pos = slean_lean::data::data::position::to_position(ictx.file_map().clone(), &start);
    Message::mk(
        ictx.file_name().clone(),
        pos,
        LOption::none(),
        false,
        severity,
        false,
        LString::new(""),
        data,
    )
}

/// `Lake.mkMessageStringCore severity fileName caption body pos endPos? infoWithPos`: the body
/// under its caption, after `file:line:col: <severity>: ` (information only with
/// `infoWithPos`), ending in a newline.
#[lean_obj::lean_export("Lake.mkMessageStringCore", boxed, repr(x0 = u8))]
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
        let head = slean_lean::data::vocab::message_format::mk_error_string_with_pos(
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

/// `Lake.mkMessageString msg includeEndPos infoWithPos`: the printed message, its data rendered
/// (with its end position only when `includeEndPos`).
#[lean_obj::lean_export("Lake.mkMessageString", reads = line, world, boxed)]
pub fn mk_message_string(msg: Message, include_end_pos: bool, info_with_pos: bool) -> LString {
    let end_pos = if include_end_pos {
        msg.end_pos().clone()
    } else {
        LOption::none()
    };
    let s = slean_lean::data::vocab::message_format::message_to_string(msg.data().clone());
    mk_message_string_core(
        msg.severity(),
        msg.file_name().clone(),
        msg.caption().clone(),
        s,
        msg.pos().clone(),
        end_pos,
        info_with_pos,
    )
}

/// `Lake.mkMessageLogString log`: the log's messages printed one after the other (information
/// with its position).
#[lean_obj::lean_export("Lake.mkMessageLogString", reads = line, world, boxed)]
pub fn mk_message_log_string(log: &MessageLog) -> LString {
    use lean_types::containers::ListApi;
    let mut out = String::new();
    for m in slean_lean::data::vocab::message::to_list(log).iter() {
        out.push_str(mk_message_string(m.clone(), false, true).as_str());
    }
    LString::new(&out)
}
