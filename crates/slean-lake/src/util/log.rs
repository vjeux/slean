//! Port of Lake's `Lake.Util.Log` (`src/lake/Lake/Util/Log.lean`): log levels, entries and logs.
//! The logging monads and transformers (`MonadLog` instances, `LogT`, `ELogT`, `LoggerIO`, ...),
//! which take or build closures, and the derived instances are the original's. Lake code is not
//! under a heartbeat budget.
//!
//! `LogLevel`: 0 `trace`, 1 `info`, 2 `warning`, 3 `error`; `Verbosity`: 0 `quiet`, 1 `normal`,
//! 2 `verbose`; `MessageSeverity`: 0 `information`, 1 `warning`, 2 `error`. A `LogEntry` holds
//! its message and the level byte; a `Log` is its array of entries and a `Log.Pos` its `Nat`.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::lean::message::MessageSeverity;

/// `Lake.Ansi.chalk colorCode text`: `ESC[1;{colorCode}m{text}ESC[m`.
pub fn chalk(color: &LString, text: &LString) -> LString {
    LString::new(&chalk_str(color.as_str(), text.as_str()))
}

fn chalk_str(color: &str, text: &str) -> String {
    format!("\x1B[1;{color}m{text}\x1B[m")
}

/// `Lake.LogLevel.icon`.
pub fn icon(lv: u8) -> char {
    match lv {
        0 | 1 => 'ℹ',
        2 => '⚠',
        _ => '✖',
    }
}

fn ansi_color_str(lv: u8) -> &'static str {
    match lv {
        0 | 1 => "34",
        2 => "33",
        _ => "31",
    }
}

/// `Lake.LogLevel.ansiColor`.
pub fn ansi_color(lv: u8) -> LString {
    LString::new(ansi_color_str(lv))
}

fn level_str(lv: u8) -> &'static str {
    ["trace", "info", "warning", "error"][usize::from(lv.min(3))]
}

/// `Lake.LogLevel.toString`.
pub fn level_to_string(lv: u8) -> LString {
    LString::new(level_str(lv))
}

/// `LogLevel.ofString?` of a string: its ASCII-lowercased form names a level.
fn level_of_str(s: &str) -> std::option::Option<u8> {
    match s.to_ascii_lowercase().as_str() {
        "trace" => Some(0),
        "info" | "information" => Some(1),
        "warn" | "warning" => Some(2),
        "error" => Some(3),
        _ => None,
    }
}

/// `Lake.LogLevel.ofString?`.
pub fn level_of_string_q(s: LString) -> LOption<Obj> {
    LOption::from_option(level_of_str(s.as_str()).map(|lv| Obj::boxed(usize::from(lv))))
}

/// `Lake.LogLevel.ofMessageSeverity`.
pub fn of_message_severity(sev: MessageSeverity) -> u8 {
    match sev {
        MessageSeverity::Information => 1,
        MessageSeverity::Warning => 2,
        _ => 3,
    }
}

/// `Lake.LogLevel.toMessageSeverity`.
pub fn to_message_severity(lv: u8) -> MessageSeverity {
    match lv {
        0 | 1 => MessageSeverity::Information,
        2 => MessageSeverity::Warning,
        _ => MessageSeverity::Error,
    }
}

/// `Lake.Verbosity.minLogLv`.
pub fn min_log_lv(v: u8) -> u8 {
    match v {
        0 => 2,
        1 => 1,
        _ => 0,
    }
}

/// A `LogEntry` object.
fn entry(lv: u8, message: LString) -> Obj {
    Obj::new_ctor(0, [message.into_obj()], 1).u8(0, lv).finish()
}

/// An entry's level and message.
fn entry_fields(e: &Obj) -> (u8, &LString) {
    let c = e.ctor().expect("a LogEntry is a structure");
    (c.u8(0), LString::cast_ref(c.field(0)))
}

fn entry_string(e: &Obj, use_ansi: bool) -> String {
    let (lv, msg) = entry_fields(e);
    if use_ansi {
        let pre = chalk_str(ansi_color_str(lv), &format!("{}:", level_str(lv)));
        format!("{pre} {}", msg.as_str())
    } else {
        format!("{}: {}", level_str(lv), msg.as_str())
    }
}

/// `Lake.LogEntry.toString self useAnsi`.
pub fn entry_to_string(e: &Obj, use_ansi: bool) -> LString {
    LString::new(&entry_string(e, use_ansi))
}

/// `Lake.LogEntry.trace`.
pub fn entry_trace(message: LString) -> Obj {
    entry(0, message)
}

/// `Lake.LogEntry.info`.
pub fn entry_info(message: LString) -> Obj {
    entry(1, message)
}

/// `Lake.LogEntry.warning`.
pub fn entry_warning(message: LString) -> Obj {
    entry(2, message)
}

/// `Lake.LogEntry.error`.
pub fn entry_error(message: LString) -> Obj {
    entry(3, message)
}

fn entries(log: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(log)
}

/// `Lake.Log.isEmpty`.
pub fn log_is_empty(log: &Obj) -> bool {
    entries(log).is_empty()
}

/// `Lake.Log.hasEntries`.
pub fn log_has_entries(log: &Obj) -> bool {
    !entries(log).is_empty()
}

/// `Lake.Log.endPos`: the number of entries.
pub fn log_end_pos(log: &Obj) -> Obj {
    Nat::from_u64(entries(log).len() as u64).into_obj()
}

/// `Lake.Log.push`.
pub fn log_push(log: Obj, e: Obj) -> Obj {
    LArray::<Obj>::from_obj(log).push(e).into_obj()
}

/// `Lake.Log.append`.
pub fn log_append(log: Obj, o: &Obj) -> Obj {
    let mut a = LArray::<Obj>::from_obj(log);
    for e in entries(o).iter() {
        a = a.push(e.clone());
    }
    a.into_obj()
}

/// An array position as `Array.extract` and `shrink` read it (`Nat`s beyond the size clamp).
fn pos(n: &Obj, len: usize) -> usize {
    Nat::cast_ref(n)
        .to_u64()
        .map_or(len, |v| (v as usize).min(len))
}

/// `Lake.Log.extract log start stop`: the entries from `start` to `stop` (`Array.extract`).
pub fn log_extract(log: &Obj, start: Obj, stop: Obj) -> Obj {
    let a = entries(log);
    let (start, stop) = (pos(&start, a.len()), pos(&stop, a.len()));
    let v: Vec<Obj> = (start..stop.max(start))
        .filter_map(|i| a.get(i).cloned())
        .collect();
    LArray::from_vec(v).into_obj()
}

/// `Lake.Log.dropFrom log pos`: the entries before `pos` (`Array.shrink`).
pub fn log_drop_from(log: Obj, p: &Obj) -> Obj {
    let a = entries(&log);
    let n = pos(p, a.len());
    if n == a.len() {
        return log;
    }
    let v: Vec<Obj> = (0..n).filter_map(|i| a.get(i).cloned()).collect();
    LArray::from_vec(v).into_obj()
}

/// `Lake.Log.toString`: each entry's `toString` and a newline.
pub fn log_to_string(log: &Obj) -> LString {
    let mut s = String::new();
    for e in entries(log).iter() {
        s.push_str(&entry_string(e, false));
        s.push('\n');
    }
    LString::new(&s)
}

/// `Lake.Log.maxLv`: the highest level, from `trace`.
pub fn log_max_lv(log: &Obj) -> u8 {
    entries(log)
        .iter()
        .map(|e| entry_fields(e).0)
        .fold(0, u8::max)
}

// ----- Output streams, a log's size and splits, and log entries of serialized messages.

/// `Lake.AnsiMode.isEnabled out mode` (`auto` 0: whether `out` is a terminal; `ansi` 1;
/// `noAnsi` 2).
pub fn ansi_mode_is_enabled(out: lean_types::init::system::io::Stream, mode: u8) -> bool {
    match mode {
        0 => {
            // `out.isTty`, a `BaseIO` action: the closure returns the boxed `Bool`.
            let f = lean_obj::closure::Closure::cast_ref(
                out.as_obj().ctor().expect("a Stream").field(5),
            );
            f.apply1(Obj::boxed(0)).unbox() == Some(1)
        }
        1 => true,
        _ => false,
    }
}

/// `Lake.OutStream.get`: standard output (`stdout`, box 0), standard error (`stderr`, box 1)
/// or the given stream (`stream s`).
pub fn out_stream_get(o: &Obj) -> lean_types::init::system::io::Stream {
    match o.unbox() {
        Some(0) => lean_calls::init::system::io::get_stdout(),
        Some(_) => lean_calls::init::system::io::get_stderr(),
        None => lean_types::init::system::io::Stream::cast_ref(
            o.ctor().expect("OutStream.stream").field(0),
        )
        .clone(),
    }
}

/// `Lake.logToStream e out minLv useAnsi`: the entry and a newline, if it is at least `minLv`
/// (errors writing are ignored).
pub fn log_to_stream(
    e: &Obj,
    out: lean_types::init::system::io::Stream,
    min_lv: u8,
    use_ansi: bool,
) {
    if entry_fields(e).0 >= min_lv {
        let line = format!("{}\n", entry_string(e, use_ansi));
        let put =
            lean_obj::closure::Closure::cast_ref(out.as_obj().ctor().expect("a Stream").field(4));
        let _ = lean_obj::closure::decode_est_out(
            put.apply2(LString::new(&line).into_obj(), Obj::boxed(0)),
        );
    }
}

/// `Lake.OutStream.logEntry self e minLv ansiMode`.
pub fn out_stream_log_entry(o: &Obj, e: &Obj, min_lv: u8, ansi_mode: u8) {
    let out = out_stream_get(o);
    let use_ansi = ansi_mode_is_enabled(out.clone(), ansi_mode);
    log_to_stream(e, out, min_lv, use_ansi);
}

/// `Lake.Log.empty`.
pub fn log_empty() -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// `Lake.Log.size`.
pub fn log_size(log: &Obj) -> Nat {
    Nat::from_u64(entries(log).len() as u64)
}

/// `Lake.Log.takeFrom log pos`: the entries from `pos` on.
pub fn log_take_from(log: &Obj, pos: Obj) -> Obj {
    log_extract(log, pos, log_end_pos(log))
}

/// `Lake.Log.split log pos`: the entries before `pos`, and the rest.
pub fn log_split(log: Obj, pos: Obj) -> lean_types::Prod<Obj, Obj> {
    use lean_types::containers::ProdApi;
    let rest = log_take_from(&log, pos.clone());
    lean_types::Prod::new(log_drop_from(log, &pos), rest)
}

/// `Lake.Log.any f log`.
pub fn log_any(f: Obj, log: Obj) -> bool {
    let f = lean_obj::closure::Closure::cast_ref(&f);
    entries(&log)
        .iter()
        .any(|e| f.apply1(e.clone()).unbox() == Some(1))
}

/// `Lake.Log.filter f log`.
pub fn log_filter(f: Obj, log: Obj) -> Obj {
    let f = lean_obj::closure::Closure::cast_ref(&f);
    let kept: Vec<Obj> = entries(&log)
        .iter()
        .filter(|e| f.apply1((*e).clone()).unbox() == Some(1))
        .cloned()
        .collect();
    LArray::from_vec(kept).into_obj()
}

/// `String.trimAscii` (spaces, tabs, carriage returns and line feeds).
fn trim_ascii(s: &str) -> &str {
    s.trim_matches([' ', '\t', '\r', '\n'])
}

/// `Lake.LogEntry.ofSerialMessage msg`: the message at its position (`file:line:col: text`,
/// the caption first when it has one), at the level of its severity. A `SerialMessage` holds its
/// `BaseMessage String` (`fileName`, `pos`, `endPos`, `caption`, `data`, then the bytes
/// `keepFullRange`, `severity` and `isSilent`) and its kind.
pub fn entry_of_serial_message(msg: lean_types::lean::message::SerialMessage) -> Obj {
    let base = msg
        .as_obj()
        .ctor()
        .expect("a SerialMessage")
        .field(0)
        .clone();
    let c = base.ctor().expect("a BaseMessage");
    let file = LString::cast_ref(c.field(0)).as_str().to_string();
    let pos = c.field(1).ctor().expect("a Position");
    let (line, col) = (Nat::cast_ref(pos.field(0)), Nat::cast_ref(pos.field(1)));
    let caption = trim_ascii(LString::cast_ref(c.field(3)).as_str());
    let data = trim_ascii(LString::cast_ref(c.field(4)).as_str());
    let text = if caption.is_empty() {
        data.to_string()
    } else {
        format!("{caption}:\n{data}")
    };
    // `LogLevel.ofMessageSeverity`: information, warning, error → info, warning, error.
    let level = match c.u8(1) {
        0 => 1,
        1 => 2,
        _ => 3,
    };
    entry(level, LString::new(&format!("{file}:{line}:{col}: {text}")))
}

/// `Lake.LogEntry.ofMessage msg`: the entry of the serialized message.
pub fn entry_of_message(
    msg: lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>,
) -> Obj {
    entry_of_serial_message(lean_calls::lean::message::serialize(msg))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn levels_as_lake_names_them() {
        assert_eq!(level_of_str("WARN"), Some(2));
        assert_eq!(level_of_str("Information"), Some(1));
        assert_eq!(level_of_str("fatal"), None);
        assert_eq!(chalk_str("31", "error:"), "\x1B[1;31merror:\x1B[m");
        assert_eq!((min_log_lv(0), min_log_lv(1), min_log_lv(2)), (2, 1, 0));
        assert_eq!(of_message_severity(to_message_severity(0)), 1);
        assert_eq!(icon(2), '⚠');
    }
}
