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
#[lean_obj::lean_export("Lake.Ansi.chalk", boxed)]
pub fn chalk(color: &LString, text: &LString) -> LString {
    LString::new(&chalk_str(color.as_str(), text.as_str()))
}

fn chalk_str(color: &str, text: &str) -> String {
    format!("\x1B[1;{color}m{text}\x1B[m")
}

/// `Lake.LogLevel.icon`.
#[lean_obj::lean_export("Lake.LogLevel.icon", boxed)]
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
#[lean_obj::lean_export("Lake.LogLevel.ansiColor", boxed)]
pub fn ansi_color(lv: u8) -> LString {
    LString::new(ansi_color_str(lv))
}

fn level_str(lv: u8) -> &'static str {
    ["trace", "info", "warning", "error"][usize::from(lv.min(3))]
}

/// `Lake.LogLevel.toString`.
#[lean_obj::lean_export("Lake.LogLevel.toString", boxed)]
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
#[lean_obj::lean_export("Lake.LogLevel.ofString?")]
pub fn level_of_string_q(s: LString) -> LOption<Obj> {
    LOption::from_option(level_of_str(s.as_str()).map(|lv| Obj::boxed(usize::from(lv))))
}

/// `Lake.LogLevel.ofMessageSeverity`.
#[lean_obj::lean_export("Lake.LogLevel.ofMessageSeverity", boxed, repr(x0 = u8))]
pub fn of_message_severity(sev: MessageSeverity) -> u8 {
    match sev {
        MessageSeverity::Information => 1,
        MessageSeverity::Warning => 2,
        _ => 3,
    }
}

/// `Lake.LogLevel.toMessageSeverity`.
#[lean_obj::lean_export("Lake.LogLevel.toMessageSeverity", boxed, ret_repr = u8)]
pub fn to_message_severity(lv: u8) -> MessageSeverity {
    match lv {
        0 | 1 => MessageSeverity::Information,
        2 => MessageSeverity::Warning,
        _ => MessageSeverity::Error,
    }
}

/// `Lake.Verbosity.minLogLv`.
#[lean_obj::lean_export("Lake.Verbosity.minLogLv", boxed)]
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
#[lean_obj::lean_export("Lake.LogEntry.toString", boxed)]
pub fn entry_to_string(e: &Obj, use_ansi: bool) -> LString {
    LString::new(&entry_string(e, use_ansi))
}

/// `Lake.LogEntry.trace`.
#[lean_obj::lean_export("Lake.LogEntry.trace")]
pub fn entry_trace(message: LString) -> Obj {
    entry(0, message)
}

/// `Lake.LogEntry.info`.
#[lean_obj::lean_export("Lake.LogEntry.info")]
pub fn entry_info(message: LString) -> Obj {
    entry(1, message)
}

/// `Lake.LogEntry.warning`.
#[lean_obj::lean_export("Lake.LogEntry.warning")]
pub fn entry_warning(message: LString) -> Obj {
    entry(2, message)
}

/// `Lake.LogEntry.error`.
#[lean_obj::lean_export("Lake.LogEntry.error")]
pub fn entry_error(message: LString) -> Obj {
    entry(3, message)
}

fn entries(log: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(log)
}

/// `Lake.Log.isEmpty`.
#[lean_obj::lean_export("Lake.Log.isEmpty", boxed)]
pub fn log_is_empty(log: &Obj) -> bool {
    entries(log).is_empty()
}

/// `Lake.Log.hasEntries`.
#[lean_obj::lean_export("Lake.Log.hasEntries", boxed)]
pub fn log_has_entries(log: &Obj) -> bool {
    !entries(log).is_empty()
}

/// `Lake.Log.endPos`: the number of entries.
#[lean_obj::lean_export("Lake.Log.endPos", boxed)]
pub fn log_end_pos(log: &Obj) -> Obj {
    Nat::from_u64(entries(log).len() as u64).into_obj()
}

/// `Lake.Log.push`.
#[lean_obj::lean_export("Lake.Log.push")]
pub fn log_push(log: Obj, e: Obj) -> Obj {
    LArray::<Obj>::from_obj(log).push(e).into_obj()
}

/// `Lake.Log.append`.
#[lean_obj::lean_export("Lake.Log.append", boxed)]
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
#[lean_obj::lean_export("Lake.Log.extract", boxed)]
pub fn log_extract(log: &Obj, start: Obj, stop: Obj) -> Obj {
    let a = entries(log);
    let (start, stop) = (pos(&start, a.len()), pos(&stop, a.len()));
    let v: Vec<Obj> = (start..stop.max(start))
        .filter_map(|i| a.get(i).cloned())
        .collect();
    LArray::from_vec(v).into_obj()
}

/// `Lake.Log.dropFrom log pos`: the entries before `pos` (`Array.shrink`).
#[lean_obj::lean_export("Lake.Log.dropFrom", boxed)]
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
#[lean_obj::lean_export("Lake.Log.toString", boxed)]
pub fn log_to_string(log: &Obj) -> LString {
    let mut s = String::new();
    for e in entries(log).iter() {
        s.push_str(&entry_string(e, false));
        s.push('\n');
    }
    LString::new(&s)
}

/// `Lake.Log.maxLv`: the highest level, from `trace`.
#[lean_obj::lean_export("Lake.Log.maxLv", boxed)]
pub fn log_max_lv(log: &Obj) -> u8 {
    entries(log)
        .iter()
        .map(|e| entry_fields(e).0)
        .fold(0, u8::max)
}

// ----- Output streams, a log's size and splits, and log entries of serialized messages.

/// `Lake.AnsiMode.isEnabled out mode` (`auto` 0: whether `out` is a terminal; `ansi` 1;
/// `noAnsi` 2).
#[lean_obj::lean_export("Lake.AnsiMode.isEnabled", world, boxed)]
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
#[lean_obj::lean_export("Lake.OutStream.get", world, boxed)]
pub fn out_stream_get(o: &Obj) -> lean_types::init::system::io::Stream {
    match o.unbox() {
        Some(0) => lean_types::externs::init::system::io::get_stdout(),
        Some(_) => lean_types::externs::init::system::io::get_stderr(),
        None => lean_types::init::system::io::Stream::cast_ref(
            o.ctor().expect("OutStream.stream").field(0),
        )
        .clone(),
    }
}

/// `Lake.logToStream e out minLv useAnsi`: the entry and a newline, if it is at least `minLv`
/// (errors writing are ignored).
#[lean_obj::lean_export("Lake.logToStream", world, boxed)]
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
#[lean_obj::lean_export("Lake.OutStream.logEntry", world, boxed)]
pub fn out_stream_log_entry(o: &Obj, e: &Obj, min_lv: u8, ansi_mode: u8) {
    let out = out_stream_get(o);
    let use_ansi = ansi_mode_is_enabled(out.clone(), ansi_mode);
    log_to_stream(e, out, min_lv, use_ansi);
}

/// `Lake.Log.empty`.
#[lean_obj::lean_export("Lake.Log.empty", module = "Lake.Util.Log")]
pub fn log_empty() -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// `Lake.Log.size`.
#[lean_obj::lean_export("Lake.Log.size", boxed)]
pub fn log_size(log: &Obj) -> Nat {
    Nat::from_u64(entries(log).len() as u64)
}

/// `Lake.Log.takeFrom log pos`: the entries from `pos` on.
#[lean_obj::lean_export("Lake.Log.takeFrom", boxed)]
pub fn log_take_from(log: &Obj, pos: Obj) -> Obj {
    log_extract(log, pos, log_end_pos(log))
}

/// `Lake.Log.split log pos`: the entries before `pos`, and the rest.
#[lean_obj::lean_export("Lake.Log.split")]
pub fn log_split(log: Obj, pos: Obj) -> lean_types::Prod<Obj, Obj> {
    use lean_types::containers::ProdApi;
    let rest = log_take_from(&log, pos.clone());
    lean_types::Prod::new(log_drop_from(log, &pos), rest)
}

/// `Lake.Log.any f log`.
#[lean_obj::lean_export("Lake.Log.any", boxed)]
pub fn log_any(f: Obj, log: Obj) -> bool {
    let f = lean_obj::closure::Closure::cast_ref(&f);
    entries(&log)
        .iter()
        .any(|e| f.apply1(e.clone()).unbox() == Some(1))
}

/// `Lake.Log.filter f log`.
#[lean_obj::lean_export("Lake.Log.filter")]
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
#[lean_obj::lean_export("Lake.LogEntry.ofSerialMessage")]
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
#[lean_obj::lean_export("Lake.LogEntry.ofMessage", world, boxed)]
pub fn entry_of_message(
    msg: lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>,
) -> Obj {
    entry_of_serial_message(slean_lean::data::vocab::message_format::message_serialize(
        msg,
    ))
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

// ----- The module's instances, built in Rust (spec 002 FR16): each class instance of a method
// is the closure over the method's exported symbol (the shape compiled code builds).

lean_obj::import! {
    pap fn log_io_lift_io_pap() -> lean_obj::closure::Closure = "l_Lake_LogIO_instMonadLiftIO___lam__0___boxed" / 4;
    pap fn log_append_pap() -> lean_obj::closure::Closure = "l_Lake_Log_append___boxed" / 2;
    pap fn log_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_Log_toString___boxed" / 1;
    pap fn logger_io_error_pap() -> lean_obj::closure::Closure = "l_Lake_LoggerIO_instMonadError___lam__0___boxed" / 4;
    pap fn logger_io_lift_io_pap() -> lean_obj::closure::Closure = "l_Lake_LoggerIO_instMonadLiftIO___lam__0___boxed" / 4;
    pap fn logger_io_log_entry_pap() -> lean_obj::closure::Closure = "l_Lake_LoggerIO_instMonadLiftLogIO___lam__0___boxed" / 4;
    pap fn logger_io_replay_log_pap(m: Obj, lift: Obj, log_entry: Obj) -> lean_obj::closure::Closure = "l_Lake_LoggerIO_instMonadLiftLogIO___lam__2___boxed" / 7;
    pap fn coe_handle_pap() -> lean_obj::closure::Closure = "l_Lake_instCoeHandleOutStream___lam__0" / 1;
    pap fn coe_stream_pap() -> lean_obj::closure::Closure = "l_Lake_instCoeStreamOutStream___lam__0" / 1;
    pap fn from_json_log_entry_pap() -> lean_obj::closure::Closure = "l_Lake_instFromJsonLogEntry_fromJson" / 1;
    pap fn from_json_log_pap(inst: Obj) -> lean_obj::closure::Closure = "l_Lake_instFromJsonLog___lam__0" / 2;
    pap fn from_json_log_level_pap() -> lean_obj::closure::Closure = "l_Lake_instFromJsonLogLevel_fromJson" / 1;
    pap fn max_log_level_pap() -> lean_obj::closure::Closure = "l_Lake_instMaxLogLevel___lam__0___boxed" / 2;
    pap fn max_pos_pap() -> lean_obj::closure::Closure = "l_Lake_instMaxPos___lam__0___boxed" / 2;
    pap fn max_verbosity_pap() -> lean_obj::closure::Closure = "l_Lake_instMaxVerbosity___lam__0___boxed" / 2;
    pap fn min_log_level_pap() -> lean_obj::closure::Closure = "l_Lake_instMinLogLevel___lam__0___boxed" / 2;
    pap fn min_pos_pap() -> lean_obj::closure::Closure = "l_Lake_instMinPos___lam__0___boxed" / 2;
    pap fn min_verbosity_pap() -> lean_obj::closure::Closure = "l_Lake_instMinVerbosity___lam__0___boxed" / 2;
    pap fn ord_log_level_pap() -> lean_obj::closure::Closure = "l_Lake_instOrdLogLevel_ord___boxed" / 2;
    pap fn ord_pos_pap() -> lean_obj::closure::Closure = "l_Lake_instOrdPos___lam__0___boxed" / 2;
    pap fn ord_verbosity_pap() -> lean_obj::closure::Closure = "l_Lake_instOrdVerbosity_ord___boxed" / 2;
    pap fn repr_ansi_mode_pap() -> lean_obj::closure::Closure = "l_Lake_instReprAnsiMode_repr___boxed" / 2;
    pap fn repr_log_level_pap() -> lean_obj::closure::Closure = "l_Lake_instReprLogLevel_repr___boxed" / 2;
    pap fn repr_verbosity_pap() -> lean_obj::closure::Closure = "l_Lake_instReprVerbosity_repr___boxed" / 2;
    pap fn to_json_log_entry_pap() -> lean_obj::closure::Closure = "l_Lake_instToJsonLogEntry_toJson___boxed" / 1;
    pap fn to_json_log_pap(inst: Obj) -> lean_obj::closure::Closure = "l_Lake_instToJsonLog___lam__0" / 2;
    pap fn to_json_log_level_pap() -> lean_obj::closure::Closure = "l_Lake_instToJsonLogLevel_toJson___boxed" / 1;
    pap fn to_string_log_entry_pap() -> lean_obj::closure::Closure = "l_Lake_instToStringLogEntry___lam__0___boxed" / 1;
}

/// `Lake.LogIO.instMonadLiftIO`: `⟨MonadError.runIO⟩`.
#[lean_obj::lean_export("Lake.LogIO.instMonadLiftIO", module = "Lake.Util.Log")]
pub fn log_io_inst_monad_lift_io() -> Obj {
    log_io_lift_io_pap().into_obj()
}

/// `Lake.LoggerIO.instMonadError`: `⟨MonadLog.error⟩`.
#[lean_obj::lean_export("Lake.LoggerIO.instMonadError", module = "Lake.Util.Log")]
pub fn logger_io_inst_monad_error() -> Obj {
    logger_io_error_pap().into_obj()
}

/// `Lake.LoggerIO.instMonadLiftIO`: `⟨MonadError.runIO⟩`.
#[lean_obj::lean_export("Lake.LoggerIO.instMonadLiftIO", module = "Lake.Util.Log")]
pub fn logger_io_inst_monad_lift_io() -> Obj {
    logger_io_lift_io_pap().into_obj()
}

/// `Lake.LoggerIO.instMonadLiftLogIO`: `⟨ELogT.replayLog⟩`, over `LoggerIO`'s monad
/// (`ReaderT _ (EIO Unit)`) and its logger's lifted `logEntry`.
#[lean_obj::lean_export("Lake.LoggerIO.instMonadLiftLogIO", module = "Lake.Util.Log")]
pub fn logger_io_inst_monad_lift_log_io() -> Obj {
    let m = slean_init::core_data::init::prelude::reader_t_inst_monad(
        slean_init::system::init::system::io::inst_monad_eio(),
    )
    .into_obj();
    logger_io_replay_log_pap(
        m,
        logger_io_log_entry_pap().into_obj(),
        logger_io_log_entry_pap().into_obj(),
    )
    .into_obj()
}

/// `Lake.Log.instAppend`: `⟨Log.append⟩`.
#[lean_obj::lean_export("Lake.Log.instAppend", module = "Lake.Util.Log")]
pub fn log_inst_append() -> Obj {
    log_append_pap().into_obj()
}

/// `Lake.Log.instEmptyCollection`: `⟨Log.empty⟩`.
#[lean_obj::lean_export("Lake.Log.instEmptyCollection", module = "Lake.Util.Log")]
pub fn log_inst_empty_collection() -> Obj {
    log_empty()
}

/// `Lake.Log.instToString`: `⟨Log.toString⟩`.
#[lean_obj::lean_export("Lake.Log.instToString", module = "Lake.Util.Log")]
pub fn log_inst_to_string() -> Obj {
    log_to_string_pap().into_obj()
}

/// `Lake.instCoeHandleOutStream`: `⟨fun h => .stream (.ofHandle h)⟩`.
#[lean_obj::lean_export("Lake.instCoeHandleOutStream", module = "Lake.Util.Log")]
pub fn inst_coe_handle_out_stream() -> Obj {
    coe_handle_pap().into_obj()
}

/// `Lake.instCoeStreamOutStream`: `⟨.stream⟩`.
#[lean_obj::lean_export("Lake.instCoeStreamOutStream", module = "Lake.Util.Log")]
pub fn inst_coe_stream_out_stream() -> Obj {
    coe_stream_pap().into_obj()
}

/// `Lake.instFromJsonLogEntry` (derived).
pub fn inst_from_json_log_entry() -> Obj {
    from_json_log_entry_pap().into_obj()
}

/// `Lake.instFromJsonLog`: `⟨(Log.mk <$> fromJson? ·)⟩`, over the entries' instance.
#[lean_obj::lean_export("Lake.instFromJsonLog", module = "Lake.Util.Log")]
pub fn inst_from_json_log() -> Obj {
    from_json_log_pap(from_json_log_entry_pap().into_obj()).into_obj()
}

/// `Lake.instFromJsonLogLevel` (derived).
pub fn inst_from_json_log_level() -> Obj {
    from_json_log_level_pap().into_obj()
}

/// `Lake.instToJsonLogEntry` (derived).
pub fn inst_to_json_log_entry() -> Obj {
    to_json_log_entry_pap().into_obj()
}

/// `Lake.instToJsonLog`: `⟨(toJson ·.entries)⟩`, over the entries' instance.
#[lean_obj::lean_export("Lake.instToJsonLog", module = "Lake.Util.Log")]
pub fn inst_to_json_log() -> Obj {
    to_json_log_pap(to_json_log_entry_pap().into_obj()).into_obj()
}

/// `Lake.instToJsonLogLevel` (derived).
pub fn inst_to_json_log_level() -> Obj {
    to_json_log_level_pap().into_obj()
}

/// `Lake.instToStringLogEntry`: `⟨LogEntry.toString⟩` (no ANSI).
#[lean_obj::lean_export("Lake.instToStringLogEntry", module = "Lake.Util.Log")]
pub fn inst_to_string_log_entry() -> Obj {
    to_string_log_entry_pap().into_obj()
}

/// `Lake.instInhabitedLogEntry.default` and `Lake.instInhabitedLogEntry`: `⟨"", .trace⟩`.
pub fn inst_inhabited_log_entry() -> Obj {
    Obj::new_ctor(0, [LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

/// `Lake.instInhabitedLog.default` and `Lake.instInhabitedLog`: `⟨#[]⟩`.
pub fn inst_inhabited_log() -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// `Lake.instOrdLogLevel` (derived).
pub fn inst_ord_log_level() -> Obj {
    ord_log_level_pap().into_obj()
}

/// `Lake.instOrdVerbosity` (derived).
pub fn inst_ord_verbosity() -> Obj {
    ord_verbosity_pap().into_obj()
}

/// `Lake.instOrdPos`: `⟨(compare ·.val ·.val)⟩`.
#[lean_obj::lean_export("Lake.instOrdPos", module = "Lake.Util.Log")]
pub fn inst_ord_pos() -> Obj {
    ord_pos_pap().into_obj()
}

/// `Lake.instMaxLogLevel`: `maxOfLe`.
#[lean_obj::lean_export("Lake.instMaxLogLevel", module = "Lake.Util.Log")]
pub fn inst_max_log_level() -> Obj {
    max_log_level_pap().into_obj()
}

/// `Lake.instMaxVerbosity`: `maxOfLe`.
#[lean_obj::lean_export("Lake.instMaxVerbosity", module = "Lake.Util.Log")]
pub fn inst_max_verbosity() -> Obj {
    max_verbosity_pap().into_obj()
}

/// `Lake.instMinLogLevel`: `minOfLe`.
#[lean_obj::lean_export("Lake.instMinLogLevel", module = "Lake.Util.Log")]
pub fn inst_min_log_level() -> Obj {
    min_log_level_pap().into_obj()
}

/// `Lake.instMinVerbosity`: `minOfLe`.
#[lean_obj::lean_export("Lake.instMinVerbosity", module = "Lake.Util.Log")]
pub fn inst_min_verbosity() -> Obj {
    min_verbosity_pap().into_obj()
}

/// `Lake.instMaxPos`: `maxOfLe`.
#[lean_obj::lean_export("Lake.instMaxPos", module = "Lake.Util.Log")]
pub fn inst_max_pos() -> Obj {
    max_pos_pap().into_obj()
}

/// `Lake.instMinPos`: `minOfLe`.
#[lean_obj::lean_export("Lake.instMinPos", module = "Lake.Util.Log")]
pub fn inst_min_pos() -> Obj {
    min_pos_pap().into_obj()
}

/// `Lake.instReprAnsiMode` (derived).
pub fn inst_repr_ansi_mode() -> Obj {
    repr_ansi_mode_pap().into_obj()
}

/// `Lake.instReprLogLevel` (derived).
pub fn inst_repr_log_level() -> Obj {
    repr_log_level_pap().into_obj()
}

/// `Lake.instReprVerbosity` (derived).
pub fn inst_repr_verbosity() -> Obj {
    repr_verbosity_pap().into_obj()
}

/// `Lake.Log.instInhabitedPos.default`, `Lake.Log.instInhabitedPos` and `Lake.instOfNatPos`:
/// position 0.
#[lean_obj::lean_export("Lake.instOfNatPos", module = "Lake.Util.Log")]
pub fn inst_pos_zero() -> Obj {
    Nat::from_u64(0).into_obj()
}

/// `Lake.instLELogLevel` and the other `LE`/`LT` instances of the module: a structure of a
/// proof (nothing at run time).
#[lean_obj::lean_export("Lake.instLTVerbosity", module = "Lake.Util.Log")]
#[lean_obj::lean_export("Lake.instLTPos", module = "Lake.Util.Log")]
#[lean_obj::lean_export("Lake.instLTLogLevel", module = "Lake.Util.Log")]
#[lean_obj::lean_export("Lake.instLEVerbosity", module = "Lake.Util.Log")]
#[lean_obj::lean_export("Lake.instLEPos", module = "Lake.Util.Log")]
#[lean_obj::lean_export("Lake.instLELogLevel", module = "Lake.Util.Log")]
pub fn inst_le() -> Obj {
    Obj::boxed(0)
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps) and the
// derived orders of the enumerations.

fn apply(f: &Obj, args: Vec<Obj>) -> Obj {
    lean_obj::closure::Closure::cast_ref(f).apply(args)
}

/// The derived `Ord` of an enumeration: by constructor index (0 `lt`, 1 `eq`, 2 `gt`).
fn enum_cmp(a: u8, b: u8) -> u8 {
    match a.cmp(&b) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `Lake.instOrdLogLevel.ord` (derived): by constructor index.
pub fn inst_ord_log_level_ord(a: u8, b: u8) -> u8 {
    enum_cmp(a, b)
}

/// `Lake.instOrdVerbosity.ord` (derived): by constructor index.
pub fn inst_ord_verbosity_ord(a: u8, b: u8) -> u8 {
    enum_cmp(a, b)
}

/// `Lake.instMaxLogLevel._lam_0`: `maxOfLe` (`a` if `a > b`).
#[lean_obj::lean_export("Lake.instMaxLogLevel._lam_0", boxed)]
pub fn inst_max_log_level_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { a } else { b }
}

/// `Lake.instMinLogLevel._lam_0`: `minOfLe` (`b` if `a > b`).
#[lean_obj::lean_export("Lake.instMinLogLevel._lam_0", boxed)]
pub fn inst_min_log_level_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { b } else { a }
}

/// `Lake.instMaxVerbosity._lam_0`: `maxOfLe`.
#[lean_obj::lean_export("Lake.instMaxVerbosity._lam_0", boxed)]
pub fn inst_max_verbosity_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { a } else { b }
}

/// `Lake.instMinVerbosity._lam_0`: `minOfLe`.
#[lean_obj::lean_export("Lake.instMinVerbosity._lam_0", boxed)]
pub fn inst_min_verbosity_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { b } else { a }
}

/// `Lake.instMaxPos._lam_0`: `maxOfLe` over `·.val ≤ ·.val` (`b` if `a ≤ b`).
#[lean_obj::lean_export("Lake.instMaxPos._lam_0", boxed)]
pub fn inst_max_pos_lam_0(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        b.clone()
    } else {
        a.clone()
    }
}

/// `Lake.instMinPos._lam_0`: `minOfLe` over `·.val ≤ ·.val` (`a` if `a ≤ b`).
#[lean_obj::lean_export("Lake.instMinPos._lam_0", boxed)]
pub fn inst_min_pos_lam_0(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lake.instOrdPos._lam_0`: `compare ·.val ·.val`.
#[lean_obj::lean_export("Lake.instOrdPos._lam_0", boxed)]
pub fn inst_ord_pos_lam_0(a: &Obj, b: &Obj) -> u8 {
    match Nat::cast_ref(a).cmp(Nat::cast_ref(b)) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `Lake.instToStringLogEntry._lam_0`: `LogEntry.toString` with no ANSI.
#[lean_obj::lean_export("Lake.instToStringLogEntry._lam_0", boxed)]
pub fn inst_to_string_log_entry_lam_0(e: &Obj) -> Obj {
    entry_to_string(e, false).into_obj()
}

/// `Lake.instCoeHandleOutStream._lam_0`: `.stream (.ofHandle h)`.
#[lean_obj::lean_export("Lake.instCoeHandleOutStream._lam_0")]
pub fn inst_coe_handle_out_stream_lam_0(h: Obj) -> Obj {
    Obj::new_ctor(
        2,
        [slean_init::system::init::system::io::of_handle(h).into_obj()],
        0,
    )
    .finish()
}

/// `Lake.instCoeStreamOutStream._lam_0`: `.stream`.
#[lean_obj::lean_export("Lake.instCoeStreamOutStream._lam_0")]
pub fn inst_coe_stream_out_stream_lam_0(s: Obj) -> Obj {
    Obj::new_ctor(2, [s], 0).finish()
}

/// `Lake.instFromJsonLog._lam_0`: `Log.mk <$> fromJson? j` (the entries' instance first).
#[lean_obj::lean_export("Lake.instFromJsonLog._lam_0")]
pub fn inst_from_json_log_lam_0(inst: Obj, j: Obj) -> Obj {
    slean_lean::data::data::json_from_to::array_from_json_q(
        lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(inst),
        lean_types::lean::data::json::basic::Json::from_obj(j),
    )
    .into_obj()
}

/// `Lake.instToJsonLog._lam_0`: `toJson log.entries` (the entries' instance first).
#[lean_obj::lean_export("Lake.instToJsonLog._lam_0")]
pub fn inst_to_json_log_lam_0(inst: Obj, log: Obj) -> Obj {
    slean_lean::data::data::json_from_to::array_to_json(
        lean_types::lean::data::json::from_to_json::basic::ToJson::from_obj(inst),
        LArray::from_obj(log),
    )
    .into_obj()
}

/// `LogEntry.mk msg .error`.
fn error_entry(msg: Obj) -> Obj {
    Obj::new_ctor(0, [msg], 1).u8(0, 3).finish()
}

/// `IO.Error.toString` of an error object.
fn io_error_string(e: &Obj) -> Obj {
    slean_init::system::init::system::io_error::to_string(
        lean_types::init::system::io_error::Error::from_obj(e.clone()),
    )
    .into_obj()
}

/// `Lake.LogIO.instMonadLiftIO._lam_0` (`MonadError.runIO` at `LogIO`): the action's value, or
/// its error logged as an error entry and the log position of it thrown.
#[lean_obj::lean_export("Lake.LogIO.instMonadLiftIO._lam_0", erased = [0], world, boxed)]
pub fn log_io_inst_monad_lift_io_lam_0(x: Obj, log: Obj) -> Obj {
    let r = apply(&x, vec![Obj::boxed(0)]);
    let c = r.ctor().expect("an EST.Out");
    if c.tag() == 0 {
        Obj::new_ctor(0, [c.field(0).clone(), log], 0).finish()
    } else {
        let entry = error_entry(io_error_string(c.field(0)));
        let log = LArray::<Obj>::from_obj(log);
        let pos = Nat::from_u64(log.len() as u64).into_obj();
        Obj::new_ctor(1, [pos, log.push(entry).into_obj()], 0).finish()
    }
}

/// `EST.Out.error ()`.
fn est_error_unit() -> Obj {
    Obj::new_ctor(1, [Obj::boxed(0)], 0).finish()
}

/// `Lake.LoggerIO.instMonadError._lam_0` (`MonadLog.error` at `LoggerIO`): the message logged
/// as an error entry, then `throw ()`.
#[lean_obj::lean_export("Lake.LoggerIO.instMonadError._lam_0", erased = [0], world, boxed)]
pub fn logger_io_inst_monad_error_lam_0(msg: Obj, logger: &Obj) -> Obj {
    drop(apply(logger, vec![error_entry(msg), Obj::boxed(0)]));
    est_error_unit()
}

/// `Lake.LoggerIO.instMonadLiftIO._lam_0` (`MonadError.runIO` at `LoggerIO`): the action's
/// value, or its error logged as an error entry and `throw ()`.
#[lean_obj::lean_export("Lake.LoggerIO.instMonadLiftIO._lam_0", erased = [0], world, boxed)]
pub fn logger_io_inst_monad_lift_io_lam_0(x: Obj, logger: &Obj) -> Obj {
    let r = apply(&x, vec![Obj::boxed(0)]);
    let c = r.ctor().expect("an EST.Out");
    if c.tag() == 0 {
        Obj::new_ctor(0, [c.field(0).clone()], 0).finish()
    } else {
        drop(apply(
            logger,
            vec![error_entry(io_error_string(c.field(0))), Obj::boxed(0)],
        ));
        est_error_unit()
    }
}

/// `Lake.LoggerIO.instMonadLiftLogIO._lam_0`: the logger's `logEntry e`, lifted.
#[lean_obj::lean_export("Lake.LoggerIO.instMonadLiftLogIO._lam_0", world, boxed)]
pub fn logger_io_inst_monad_lift_log_io_lam_0(_unit: Obj, e: Obj, logger: &Obj) -> Obj {
    let r = apply(logger, vec![e, Obj::boxed(0)]);
    Obj::new_ctor(0, [r], 0).finish()
}

/// `Lake.LoggerIO.instMonadLiftLogIO._lam_2` (`ELogT.replayLog` at `LogIO`, `LoggerIO`): the
/// action run on the empty log, its entries replayed to the logger, then its value, or
/// `failure` (`throw ()`) on an error.
#[lean_obj::lean_export("Lake.LoggerIO.instMonadLiftLogIO._lam_2", erased = [3], world, boxed)]
pub fn logger_io_inst_monad_lift_log_io_lam_2(
    _m: Obj,
    _lift: Obj,
    _log_entry: Obj,
    x: Obj,
    logger: &Obj,
) -> Obj {
    let r = apply(&x, vec![LArray::<Obj>::new().into_obj(), Obj::boxed(0)]);
    let c = r.ctor().expect("an EResult");
    for e in LArray::<Obj>::cast_ref(c.field(1)).iter() {
        drop(apply(logger, vec![e.clone(), Obj::boxed(0)]));
    }
    if c.tag() == 0 {
        Obj::new_ctor(0, [c.field(0).clone()], 0).finish()
    } else {
        est_error_unit()
    }
}

// ----- Running logging monads with a `LogConfig` (layout: `out` and the bytes `failLv`,
// `outLv`, `ansiMode`).

/// The default `LogConfig`: fail at `error`, output at `info`, ANSI `auto`, standard error.
pub fn default_log_config() -> Obj {
    Obj::new_ctor(0, [Obj::boxed(1)], 3)
        .u8(0, 3)
        .u8(1, 1)
        .u8(2, 0)
        .finish()
}

/// `Lake.LogIO.toBaseIO self cfg` as a Rust option: runs the action on an empty log, prints
/// the log (every entry when it failed: the action failed or logged at `failLv` or above) and
/// returns its value unless it failed.
pub fn log_io_to_base_io_with(x: Obj, cfg: &Obj) -> std::option::Option<Obj> {
    let r = lean_obj::closure::Closure::cast_ref(&x).apply(vec![log_empty(), Obj::boxed(0)]);
    let c = r.ctor().expect("an EResult");
    let a = if c.tag() == 0 {
        Some(c.field(0).clone())
    } else {
        None
    };
    let log = c.field(1).clone();
    let cc = cfg.ctor().expect("a LogConfig");
    let (fail_lv, out_lv, ansi_mode) = (cc.u8(0), cc.u8(1), cc.u8(2));
    let failed = a.is_none() || fail_lv <= log_max_lv(&log);
    let out_lv = if failed { 0 } else { out_lv };
    let out = out_stream_get(cc.field(0));
    let use_ansi = ansi_mode_is_enabled(out.clone(), ansi_mode);
    for e in entries(&log).iter() {
        log_to_stream(e, out.clone(), out_lv, use_ansi);
    }
    if failed { None } else { a }
}

// ----- The monad-generic logging helpers (over the instances the caller passes: `MonadLog m`
// is its `logEntry`, `MonadStateOf Log m` its `get`/`set`/`modifyGet`).

lean_obj::import! {
    pap fn log_message_k_pap(logger: Obj) -> lean_obj::closure::Closure = "l_Lake_logMessage___redArg___lam__0" / 2;
    pap fn entry_of_message_pap(msg: Obj) -> lean_obj::closure::Closure = "l_Lake_LogEntry_ofMessage___boxed" / 2;
    pap fn nop_k_pap(pure: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLog_nop___redArg___lam__0___boxed" / 2;
    pap fn lift_k_pap(this: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLog_lift___redArg___lam__0" / 3;
    pap fn push_k_pap(e: Obj) -> lean_obj::closure::Closure = "l_Lake_pushLogEntry___redArg___lam__0" / 2;
    pap fn push_log_entry_pap(erased: Obj, state: Obj) -> lean_obj::closure::Closure = "l_Lake_pushLogEntry" / 3;
    pap fn log_pos_k_pap() -> lean_obj::closure::Closure = "l_Lake_getLogPos___redArg___lam__0___boxed" / 1;
    pap fn take_log_k_pap() -> lean_obj::closure::Closure = "l_Lake_takeLog___redArg___lam__0" / 1;
    pap fn take_log_from_k_pap(pos: Obj) -> lean_obj::closure::Closure = "l_Lake_takeLogFrom___redArg___lam__0" / 2;
    pap fn drop_log_from_k_pap(pos: Obj) -> lean_obj::closure::Closure = "l_Lake_dropLogFrom___redArg___lam__0___boxed" / 2;
}

fn inst_field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

/// `modifyGet f` of a `MonadStateOf` instance.
fn modify_get(state: &Obj, f: lean_obj::closure::Closure) -> Obj {
    apply(&inst_field(state, 2), vec![Obj::boxed(0), f.into_obj()])
}

/// `pure ()` in the monad of a `Monad` instance.
fn pure_unit(monad: &Obj) -> Obj {
    let pure = inst_field(&inst_field(monad, 0), 1);
    apply(&pure, vec![Obj::boxed(0), Obj::boxed(0)])
}

/// `Lake.logVerbose message`: `logEntry (.trace message)`.
#[lean_obj::lean_export("Lake.logVerbose", erased = [0], boxed, red_arg(x2, x3))]
pub fn log_verbose(
    _monad: &lean_types::init::prelude::Monad<Obj>,
    logger: Obj,
    message: LString,
) -> Obj {
    apply(&logger, vec![entry(0, message)])
}

/// `Lake.logInfo message`: `logEntry (.info message)`.
#[lean_obj::lean_export("Lake.logInfo", erased = [0], boxed, red_arg(x2, x3))]
pub fn log_info(
    _monad: &lean_types::init::prelude::Monad<Obj>,
    logger: Obj,
    message: LString,
) -> Obj {
    apply(&logger, vec![entry(1, message)])
}

/// `Lake.logWarning message`: `logEntry (.warning message)`.
#[lean_obj::lean_export("Lake.logWarning", erased = [0], red_arg(x1, x2))]
pub fn log_warning(logger: Obj, message: LString) -> Obj {
    apply(&logger, vec![entry(2, message)])
}

/// `Lake.logError message`: `logEntry (.error message)`.
#[lean_obj::lean_export("Lake.logError", erased = [0], red_arg(x1, x2))]
pub fn log_error(logger: Obj, message: LString) -> Obj {
    apply(&logger, vec![entry(3, message)])
}

/// `Lake.logSerialMessage msg`: `logEntry (.ofSerialMessage msg)` unless the message is silent.
#[lean_obj::lean_export("Lake.logSerialMessage", erased = [0], red_arg(x1, x2, x3))]
pub fn log_serial_message(
    msg: lean_types::lean::message::SerialMessage,
    monad: lean_types::init::prelude::Monad<Obj>,
    logger: Obj,
) -> Obj {
    let (msg, monad) = (msg.into_obj(), monad.into_obj());
    let silent = msg
        .ctor()
        .expect("a SerialMessage")
        .field(0)
        .ctor()
        .expect("a BaseMessage")
        .u8(2);
    if silent != 0 {
        return pure_unit(&monad);
    }
    let e = entry_of_serial_message(lean_types::lean::message::SerialMessage::from_obj(msg));
    apply(&logger, vec![e])
}

/// `Lake.logMessage msg`: `logEntry (← LogEntry.ofMessage msg)` unless the message is silent.
#[lean_obj::lean_export("Lake.logMessage", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn log_message(
    msg: lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>,
    monad: lean_types::init::prelude::Monad<Obj>,
    logger: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
) -> Obj {
    let (msg, monad, lift) = (msg.into_obj(), monad.into_obj(), lift.into_obj());
    if msg.ctor().expect("a Message").u8(2) != 0 {
        return pure_unit(&monad);
    }
    let bind = inst_field(&monad, 1);
    let entry_io = apply(
        &lift,
        vec![Obj::boxed(0), entry_of_message_pap(msg).into_obj()],
    );
    apply(
        &bind,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            entry_io,
            log_message_k_pap(logger).into_obj(),
        ],
    )
}

/// `Lake.logMessage._redArg._lam_0`: `logEntry`.
#[lean_obj::lean_export("Lake.logMessage._redArg._lam_0")]
pub fn log_message_lam_0(logger: Obj, e: Obj) -> Obj {
    apply(&logger, vec![e])
}

/// `Lake.MonadLog.nop`: `logEntry _ := pure ()`.
#[lean_obj::lean_export("Lake.MonadLog.nop", erased = [0], red_arg(x1))]
pub fn monad_log_nop(pure: lean_types::init::prelude::Pure<Obj>) -> Obj {
    nop_k_pap(pure.into_obj()).into_obj()
}

/// `Lake.MonadLog.nop._redArg._lam_0`.
#[lean_obj::lean_export("Lake.MonadLog.nop._redArg._lam_0", boxed)]
pub fn monad_log_nop_lam_0(pure: Obj, _e: &Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), Obj::boxed(0)])
}

/// `Lake.MonadLog.lift self`: `logEntry e := liftM (self.logEntry e)`.
#[lean_obj::lean_export("Lake.MonadLog.lift", erased = [0, 1], red_arg(x2, x3))]
pub fn monad_log_lift(lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>, this: Obj) -> Obj {
    lift_k_pap(this, lift.into_obj()).into_obj()
}

/// `Lake.MonadLog.lift._redArg._lam_0`.
#[lean_obj::lean_export("Lake.MonadLog.lift._redArg._lam_0")]
pub fn monad_log_lift_lam_0(this: Obj, lift: Obj, e: Obj) -> Obj {
    let x = apply(&this, vec![e]);
    apply(&lift, vec![Obj::boxed(0), x])
}

/// `Lake.pushLogEntry e`: `modify (·.push e)`.
#[lean_obj::lean_export("Lake.pushLogEntry", erased = [0], red_arg(x1, x2))]
pub fn push_log_entry(state: lean_types::init::prelude::MonadStateOf<Obj>, e: Obj) -> Obj {
    modify_get(state.as_obj(), push_k_pap(e))
}

/// `Lake.pushLogEntry._redArg._lam_0`: `fun log => ((), log.push e)`.
#[lean_obj::lean_export("Lake.pushLogEntry._redArg._lam_0")]
pub fn push_log_entry_lam_0(e: Obj, log: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), log_push(log, e)], 0).finish()
}

/// `Lake.MonadLog.ofMonadState`: `⟨pushLogEntry⟩`.
#[lean_obj::lean_export("Lake.MonadLog.ofMonadState", erased = [0], red_arg(x1))]
pub fn monad_log_of_monad_state(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    push_log_entry_pap(Obj::boxed(0), state.into_obj()).into_obj()
}

/// `Lake.getLog`: `get`.
#[lean_obj::lean_export("Lake.getLog", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn get_log(state: &lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    inst_field(state.as_obj(), 0)
}

/// `Lake.getLogPos`: `(·.endPos) <$> getLog`.
#[lean_obj::lean_export("Lake.getLogPos", erased = [0], red_arg(x1, x2))]
pub fn get_log_pos(
    functor: lean_types::init::prelude::Functor<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
) -> Obj {
    let map = inst_field(functor.as_obj(), 0);
    let get = inst_field(state.as_obj(), 0);
    apply(
        &map,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            log_pos_k_pap().into_obj(),
            get,
        ],
    )
}

/// `Lake.getLogPos._redArg._lam_0`: `Log.endPos`.
#[lean_obj::lean_export("Lake.getLogPos._redArg._lam_0", boxed)]
pub fn get_log_pos_lam_0(log: &Obj) -> Obj {
    log_end_pos(log)
}

/// `Lake.takeLog`: `modifyGet fun log => (log, {})`.
#[lean_obj::lean_export("Lake.takeLog", erased = [0], red_arg(x1))]
pub fn take_log(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    modify_get(state.as_obj(), take_log_k_pap())
}

/// `Lake.takeLog._redArg._lam_0`.
#[lean_obj::lean_export("Lake.takeLog._redArg._lam_0")]
pub fn take_log_lam_0(log: Obj) -> Obj {
    Obj::new_ctor(0, [log, log_empty()], 0).finish()
}

/// `Lake.takeLogFrom pos`: `modifyGet fun log => (log.takeFrom pos, log.dropFrom pos)`.
#[lean_obj::lean_export("Lake.takeLogFrom", erased = [0], red_arg(x1, x2))]
pub fn take_log_from(state: lean_types::init::prelude::MonadStateOf<Obj>, pos: Obj) -> Obj {
    modify_get(state.as_obj(), take_log_from_k_pap(pos))
}

/// `Lake.takeLogFrom._redArg._lam_0`.
#[lean_obj::lean_export("Lake.takeLogFrom._redArg._lam_0")]
pub fn take_log_from_lam_0(pos: Obj, log: Obj) -> Obj {
    let taken = log_take_from(&log, pos.clone());
    Obj::new_ctor(0, [taken, log_drop_from(log, &pos)], 0).finish()
}

/// `Lake.dropLogFrom pos`: `modify (·.dropFrom pos)`.
#[lean_obj::lean_export("Lake.dropLogFrom", erased = [0], red_arg(x1, x2))]
pub fn drop_log_from(state: lean_types::init::prelude::MonadStateOf<Obj>, pos: Obj) -> Obj {
    modify_get(state.as_obj(), drop_log_from_k_pap(pos))
}

/// `Lake.dropLogFrom._redArg._lam_0`.
#[lean_obj::lean_export("Lake.dropLogFrom._redArg._lam_0", boxed)]
pub fn drop_log_from_lam_0(pos: &Obj, log: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), log_drop_from(log, pos)], 0).finish()
}

// ----- Log positions and errors over `MonadStateOf Log m` and `MonadExceptOf Log.Pos m` (the
// continuations are paps of the exported lambdas, as compiled code builds them).

use lean_types::init::prelude::{Monad as MonadInst, MonadExceptOf, MonadStateOf};

lean_obj::import! {
    pap fn extract_k2_pap(pure: Obj, bind: Obj, get: Obj, x: Obj) -> lean_obj::closure::Closure = "l_Lake_extractLog___redArg___lam__2" / 5;
    pap fn extract_k1_pap(pos: Obj, pure: Obj) -> lean_obj::closure::Closure = "l_Lake_extractLog___redArg___lam__1___boxed" / 3;
    pap fn extract_k0_pap(bind: Obj, get: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_extractLog___redArg___lam__0" / 4;
    pap fn with_extract_k2_pap(pure: Obj, bind: Obj, get: Obj, x: Obj) -> lean_obj::closure::Closure = "l_Lake_withExtractLog___redArg___lam__2" / 5;
    pap fn with_extract_k0_pap(pos: Obj, pure: Obj, bind: Obj, get: Obj) -> lean_obj::closure::Closure = "l_Lake_withExtractLog___redArg___lam__0" / 5;
    pap fn with_extract_k1_pap(pos: Obj, a: Obj, pure: Obj) -> lean_obj::closure::Closure = "l_Lake_withExtractLog___redArg___lam__1___boxed" / 4;
    pap fn throw_if_k2_pap(exc: Obj, pure: Obj, bind: Obj, get_pos: Obj, x: Obj) -> lean_obj::closure::Closure = "l_Lake_throwIfLogs___redArg___lam__2" / 6;
    pap fn throw_if_k0_pap(pos: Obj, exc: Obj, pure: Obj, bind: Obj, get_pos: Obj) -> lean_obj::closure::Closure = "l_Lake_throwIfLogs___redArg___lam__0" / 6;
    pap fn throw_if_k1_pap(pos: Obj, exc: Obj, pure: Obj, a: Obj) -> lean_obj::closure::Closure = "l_Lake_throwIfLogs___redArg___lam__1___boxed" / 5;
    pap fn error_pos_k0_pap(exc: Obj, x: Obj) -> lean_obj::closure::Closure = "l_Lake_withLogErrorPos___redArg___lam__0" / 3;
    pap fn error_pos_k1_pap(throw: Obj, pos: Obj) -> lean_obj::closure::Closure = "l_Lake_withLogErrorPos___redArg___lam__1___boxed" / 3;
    pap fn error_with_k1_pap(pure: Obj) -> lean_obj::closure::Closure = "l_Lake_errorWithLog___redArg___lam__1___boxed" / 2;
    pap fn error_with_k2_pap(exc: Obj, x: Obj, handler: Obj, bind: Obj) -> lean_obj::closure::Closure = "l_Lake_errorWithLog___redArg___lam__2" / 5;
    pap fn error_with_k0_pap(throw: Obj, pos: Obj) -> lean_obj::closure::Closure = "l_Lake_errorWithLog___redArg___lam__0" / 3;
    pap fn elog_error_k3_pap(exc: Obj, x: Obj, handler: Obj, bind: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_error___redArg___lam__3" / 5;
    pap fn elog_monad_error_k4_pap(monad: Obj, state: Obj, logger: Obj, exc: Obj, get_pos_fn: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_monadError___redArg___lam__4" / 7;
    pap fn elog_failure_k1_pap(exc: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_failure___redArg___lam__1" / 2;
    pap fn elog_or_else_k0_pap(y: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_orElse___redArg___lam__0" / 2;
    pap fn elog_or_else_k2_pap(state: Obj, bind: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_orElse___redArg___lam__2" / 4;
    pap fn elog_or_else_k1_pap(pos: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_orElse___redArg___lam__1___boxed" / 2;
    pap fn elog_alt_k2_pap(applicative: Obj, state: Obj, get_pos_fn: Obj, bind: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_alternative___redArg___lam__2" / 6;
    pap fn elog_alt_k4_pap(exc: Obj, state: Obj, bind: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_alternative___redArg___lam__4" / 6;
    pap fn elog_alt_k0_pap(y: Obj) -> lean_obj::closure::Closure = "l_Lake_ELog_alternative___redArg___lam__0" / 2;
}

/// A `Monad` instance's `bind`, `pure` and functor `map`, and its applicative.
struct MonadParts {
    applicative: Obj,
    bind: Obj,
    pure: Obj,
    map: Obj,
}

fn monad_parts(monad: &Obj) -> MonadParts {
    let applicative = inst_field(monad, 0);
    let functor = inst_field(&applicative, 0);
    MonadParts {
        bind: inst_field(monad, 1),
        pure: inst_field(&applicative, 1),
        map: inst_field(&functor, 0),
        applicative,
    }
}

fn bind_with(bind: &Obj, x: Obj, k: Obj) -> Obj {
    apply(bind, vec![Obj::boxed(0), Obj::boxed(0), x, k])
}

/// `getLogPos`: `(·.endPos) <$> get`.
fn log_pos_action(map: &Obj, state: &Obj) -> Obj {
    apply(
        map,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            log_pos_k_pap().into_obj(),
            inst_field(state, 0),
        ],
    )
}

/// `log.takeFrom pos` (the entries from `pos` on).
fn take_from(pos: &Obj, log: &Obj) -> Obj {
    log_take_from(log, pos.clone())
}

/// `Lake.extractLog x`: `x`'s log entries (`iniPos ← getLogPos; x; return (← getLog).takeFrom
/// iniPos`).
#[lean_obj::lean_export("Lake.extractLog", erased = [0], red_arg(x1, x2, x3))]
pub fn extract_log(monad: MonadInst<Obj>, state: MonadStateOf<Obj>, x: Obj) -> Obj {
    let m = monad_parts(monad.as_obj());
    let get = inst_field(state.as_obj(), 0);
    let k = extract_k2_pap(m.pure, m.bind.clone(), get, x).into_obj();
    bind_with(&m.bind, log_pos_action(&m.map, state.as_obj()), k)
}

/// `Lake.extractLog._redArg._lam_2`: `fun iniPos => x >>= fun _ => get >>= …`.
#[lean_obj::lean_export("Lake.extractLog._redArg._lam_2")]
pub fn extract_log_lam_2(pure: Obj, bind: Obj, get: Obj, x: Obj, pos: Obj) -> Obj {
    let k1 = extract_k1_pap(pos, pure).into_obj();
    let k0 = extract_k0_pap(bind.clone(), get, k1).into_obj();
    bind_with(&bind, x, k0)
}

/// `Lake.extractLog._redArg._lam_0`: `fun _ => get >>= k`.
#[lean_obj::lean_export("Lake.extractLog._redArg._lam_0")]
pub fn extract_log_lam_0(bind: Obj, get: Obj, k: Obj, _u: Obj) -> Obj {
    bind_with(&bind, get, k)
}

/// `Lake.extractLog._redArg._lam_1`: `fun log => pure (log.takeFrom iniPos)`.
#[lean_obj::lean_export("Lake.extractLog._redArg._lam_1", boxed)]
pub fn extract_log_lam_1(pos: Obj, pure: Obj, log: &Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), take_from(&pos, log)])
}

/// `Lake.withExtractLog x`: `x`'s value and log entries.
#[lean_obj::lean_export("Lake.withExtractLog", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn with_extract_log(monad: MonadInst<Obj>, state: MonadStateOf<Obj>, x: Obj) -> Obj {
    let m = monad_parts(monad.as_obj());
    let get = inst_field(state.as_obj(), 0);
    let k = with_extract_k2_pap(m.pure, m.bind.clone(), get, x).into_obj();
    bind_with(&m.bind, log_pos_action(&m.map, state.as_obj()), k)
}

/// `Lake.withExtractLog._redArg._lam_2`: `fun iniPos => x >>= …`.
#[lean_obj::lean_export("Lake.withExtractLog._redArg._lam_2")]
pub fn with_extract_log_lam_2(pure: Obj, bind: Obj, get: Obj, x: Obj, pos: Obj) -> Obj {
    let k = with_extract_k0_pap(pos, pure, bind.clone(), get).into_obj();
    bind_with(&bind, x, k)
}

/// `Lake.withExtractLog._redArg._lam_0`: `fun a => get >>= …`.
#[lean_obj::lean_export("Lake.withExtractLog._redArg._lam_0")]
pub fn with_extract_log_lam_0(pos: Obj, pure: Obj, bind: Obj, get: Obj, a: Obj) -> Obj {
    bind_with(&bind, get, with_extract_k1_pap(pos, a, pure).into_obj())
}

/// `Lake.withExtractLog._redArg._lam_1`: `fun log => pure (a, log.takeFrom iniPos)`.
#[lean_obj::lean_export("Lake.withExtractLog._redArg._lam_1", boxed)]
pub fn with_extract_log_lam_1(pos: Obj, a: Obj, pure: Obj, log: &Obj) -> Obj {
    let p = Obj::new_ctor(0, [a, take_from(&pos, log)], 0).finish();
    apply(&pure, vec![Obj::boxed(0), p])
}

/// `Lake.throwIfLogs x`: `x`'s value, or `throw iniPos` if it logged.
#[lean_obj::lean_export("Lake.throwIfLogs", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn throw_if_logs(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
    x: Obj,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let get_pos = log_pos_action(&m.map, state.as_obj());
    let k = throw_if_k2_pap(exc.into_obj(), m.pure, m.bind.clone(), get_pos.clone(), x).into_obj();
    bind_with(&m.bind, get_pos, k)
}

/// `Lake.throwIfLogs._redArg._lam_2`: `fun iniPos => x >>= …`.
#[lean_obj::lean_export("Lake.throwIfLogs._redArg._lam_2")]
pub fn throw_if_logs_lam_2(exc: Obj, pure: Obj, bind: Obj, get_pos: Obj, x: Obj, pos: Obj) -> Obj {
    let k = throw_if_k0_pap(pos, exc, pure, bind.clone(), get_pos).into_obj();
    bind_with(&bind, x, k)
}

/// `Lake.throwIfLogs._redArg._lam_0`: `fun a => getLogPos >>= …`.
#[lean_obj::lean_export("Lake.throwIfLogs._redArg._lam_0")]
pub fn throw_if_logs_lam_0(pos: Obj, exc: Obj, pure: Obj, bind: Obj, get_pos: Obj, a: Obj) -> Obj {
    bind_with(
        &bind,
        get_pos,
        throw_if_k1_pap(pos, exc, pure, a).into_obj(),
    )
}

/// `Lake.throwIfLogs._redArg._lam_1`: `if iniPos ≠ endPos then throw iniPos else return a`.
#[lean_obj::lean_export("Lake.throwIfLogs._redArg._lam_1", boxed)]
pub fn throw_if_logs_lam_1(pos: Obj, exc: Obj, pure: Obj, a: Obj, end: &Obj) -> Obj {
    if Nat::cast_ref(&pos) == Nat::cast_ref(end) {
        apply(&pure, vec![Obj::boxed(0), a])
    } else {
        apply(&inst_field(&exc, 0), vec![Obj::boxed(0), pos])
    }
}

/// `Lake.withLogErrorPos self`: `try self catch _ => throw iniPos`.
#[lean_obj::lean_export("Lake.withLogErrorPos", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn with_log_error_pos(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
    x: Obj,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let k = error_pos_k0_pap(exc.into_obj(), x).into_obj();
    bind_with(&m.bind, log_pos_action(&m.map, state.as_obj()), k)
}

/// `Lake.withLogErrorPos._redArg._lam_0`: `fun iniPos => tryCatch self fun _ => throw iniPos`.
#[lean_obj::lean_export("Lake.withLogErrorPos._redArg._lam_0")]
pub fn with_log_error_pos_lam_0(exc: Obj, x: Obj, pos: Obj) -> Obj {
    let handler = error_pos_k1_pap(inst_field(&exc, 0), pos).into_obj();
    apply(&inst_field(&exc, 1), vec![Obj::boxed(0), x, handler])
}

/// `Lake.withLogErrorPos._redArg._lam_1`: `fun _ => throw iniPos`.
#[lean_obj::lean_export("Lake.withLogErrorPos._redArg._lam_1", boxed)]
pub fn with_log_error_pos_lam_1(throw: Obj, pos: Obj, _e: &Obj) -> Obj {
    apply(&throw, vec![Obj::boxed(0), pos])
}

/// The common body of `errorWithLog` and `ELog.error`: `iniPos ← getLogPos; try self catch _ =>
/// pure (); throw iniPos`, with the continuation `k`.
fn error_with_log_body(
    m: &MonadParts,
    state: &Obj,
    exc: Obj,
    x: Obj,
    k: fn(Obj, Obj, Obj, Obj) -> lean_obj::closure::Closure,
) -> Obj {
    let handler = error_with_k1_pap(m.pure.clone()).into_obj();
    let cont = k(exc, x, handler, m.bind.clone()).into_obj();
    bind_with(&m.bind, log_pos_action(&m.map, state), cont)
}

/// `Lake.errorWithLog self`: runs `self`, ignores its error, then throws the log position from
/// before it.
#[lean_obj::lean_export("Lake.errorWithLog", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn error_with_log(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
    x: Obj,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    error_with_log_body(&m, state.as_obj(), exc.into_obj(), x, error_with_k2_pap)
}

/// `Lake.errorWithLog._redArg._lam_2`: `fun iniPos => tryCatch self handler >>= fun _ => throw
/// iniPos`.
#[lean_obj::lean_export("Lake.errorWithLog._redArg._lam_2")]
pub fn error_with_log_lam_2(exc: Obj, x: Obj, handler: Obj, bind: Obj, pos: Obj) -> Obj {
    let after = error_with_k0_pap(inst_field(&exc, 0), pos).into_obj();
    let caught = apply(&inst_field(&exc, 1), vec![Obj::boxed(0), x, handler]);
    bind_with(&bind, caught, after)
}

/// `Lake.errorWithLog._redArg._lam_0`: `fun _ => throw iniPos`.
#[lean_obj::lean_export("Lake.errorWithLog._redArg._lam_0")]
pub fn error_with_log_lam_0(throw: Obj, pos: Obj, _u: Obj) -> Obj {
    apply(&throw, vec![Obj::boxed(0), pos])
}

/// `Lake.errorWithLog._redArg._lam_1`: `fun _ => pure ()`.
#[lean_obj::lean_export("Lake.errorWithLog._redArg._lam_1", boxed)]
pub fn error_with_log_lam_1(pure: Obj, _e: &Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), Obj::boxed(0)])
}

/// `Lake.ELog.error msg`: `errorWithLog (logError msg)`.
#[lean_obj::lean_export("Lake.ELog.error", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn elog_error(
    monad: MonadInst<Obj>,
    logger: Obj,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
    msg: LString,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let x = apply(&logger, vec![entry(3, msg)]);
    error_with_log_body(&m, state.as_obj(), exc.into_obj(), x, elog_error_k3_pap)
}

/// `Lake.ELog.error._redArg._lam_3`: as `errorWithLog._redArg._lam_2`.
#[lean_obj::lean_export("Lake.ELog.error._redArg._lam_3")]
pub fn elog_error_lam_3(exc: Obj, x: Obj, handler: Obj, bind: Obj, pos: Obj) -> Obj {
    error_with_log_lam_2(exc, x, handler, bind, pos)
}

/// `Lake.ELog.monadError`: `⟨ELog.error⟩`.
#[lean_obj::lean_export("Lake.ELog.monadError", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn elog_monad_error(
    monad: MonadInst<Obj>,
    logger: Obj,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
) -> Obj {
    let k = log_pos_k_pap().into_obj();
    elog_monad_error_k4_pap(
        monad.into_obj(),
        state.into_obj(),
        logger,
        exc.into_obj(),
        k,
    )
    .into_obj()
}

/// `Lake.ELog.monadError._redArg._lam_4`: `ELog.error msg` (the log position closure given).
#[lean_obj::lean_export("Lake.ELog.monadError._redArg._lam_4", erased = [5])]
pub fn elog_monad_error_lam_4(
    monad: Obj,
    state: Obj,
    logger: Obj,
    exc: Obj,
    get_pos_fn: Obj,
    msg: Obj,
) -> Obj {
    let m = monad_parts(&monad);
    let x = apply(&logger, vec![entry(3, LString::from_obj(msg))]);
    let handler = error_with_k1_pap(m.pure.clone()).into_obj();
    let cont = elog_error_k3_pap(exc, x, handler, m.bind.clone()).into_obj();
    let get_pos = apply(
        &m.map,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            get_pos_fn,
            inst_field(&state, 0),
        ],
    );
    bind_with(&m.bind, get_pos, cont)
}

/// `Lake.ELog.failure`: `throw (← getLogPos)`.
#[lean_obj::lean_export("Lake.ELog.failure", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn elog_failure(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let k = elog_failure_k1_pap(exc.into_obj()).into_obj();
    bind_with(&m.bind, log_pos_action(&m.map, state.as_obj()), k)
}

/// `Lake.ELog.failure._redArg._lam_1`: `throw pos`.
#[lean_obj::lean_export("Lake.ELog.failure._redArg._lam_1")]
pub fn elog_failure_lam_1(exc: Obj, pos: Obj) -> Obj {
    apply(&inst_field(&exc, 0), vec![Obj::boxed(0), pos])
}

/// `Lake.ELog.orElse x y`: `try x catch errPos => dropLogFrom errPos; y ()`.
#[lean_obj::lean_export("Lake.ELog.orElse", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn elog_or_else(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
    x: Obj,
    y: Obj,
) -> Obj {
    let bind = inst_field(monad.as_obj(), 1);
    let k = elog_or_else_k0_pap(y).into_obj();
    let handler = elog_or_else_k2_pap(state.into_obj(), bind, k).into_obj();
    apply(
        &inst_field(exc.as_obj(), 1),
        vec![Obj::boxed(0), x, handler],
    )
}

/// `Lake.ELog.orElse._redArg._lam_0`: `fun _ => y ()`.
#[lean_obj::lean_export("Lake.ELog.orElse._redArg._lam_0")]
pub fn elog_or_else_lam_0(y: Obj, _u: Obj) -> Obj {
    apply(&y, vec![Obj::boxed(0)])
}

/// `Lake.ELog.orElse._redArg._lam_2`: `fun errPos => dropLogFrom errPos >>= k`.
#[lean_obj::lean_export("Lake.ELog.orElse._redArg._lam_2")]
pub fn elog_or_else_lam_2(state: Obj, bind: Obj, k: Obj, pos: Obj) -> Obj {
    let drop = modify_get(&state, elog_or_else_k1_pap(pos));
    bind_with(&bind, drop, k)
}

/// `Lake.ELog.orElse._redArg._lam_1`: `fun log => ((), log.dropFrom pos)`.
#[lean_obj::lean_export("Lake.ELog.orElse._redArg._lam_1", boxed)]
pub fn elog_or_else_lam_1(pos: &Obj, log: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), log_drop_from(log, pos)], 0).finish()
}

/// `Lake.ELog.alternative`: `⟨ELog.failure, ELog.orElse⟩` over the monad's applicative.
#[lean_obj::lean_export("Lake.ELog.alternative", erased = [0], red_arg(x1, x2, x3))]
pub fn elog_alternative(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
) -> lean_types::init::control::basic::Alternative<Obj> {
    let m = monad_parts(monad.as_obj());
    let (state, exc) = (state.into_obj(), exc.into_obj());
    let fail_k = elog_failure_k1_pap(exc.clone()).into_obj();
    let failure = elog_alt_k2_pap(
        m.applicative.clone(),
        state.clone(),
        log_pos_k_pap().into_obj(),
        m.bind.clone(),
        fail_k,
    )
    .into_obj();
    let or_else = elog_alt_k4_pap(exc, state, m.bind).into_obj();
    lean_types::init::control::basic::Alternative::from_obj(
        Obj::new_ctor(0, [m.applicative, failure, or_else], 0).finish(),
    )
}

/// `Lake.ELog.alternative._redArg._lam_2` (`failure`): `getLogPos >>= k`.
#[lean_obj::lean_export("Lake.ELog.alternative._redArg._lam_2", erased = [5])]
pub fn elog_alternative_lam_2(
    applicative: Obj,
    state: Obj,
    get_pos_fn: Obj,
    bind: Obj,
    k: Obj,
) -> Obj {
    let map = inst_field(&inst_field(&applicative, 0), 0);
    let get_pos = apply(
        &map,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            get_pos_fn,
            inst_field(&state, 0),
        ],
    );
    bind_with(&bind, get_pos, k)
}

/// `Lake.ELog.alternative._redArg._lam_4` (`orElse`).
#[lean_obj::lean_export("Lake.ELog.alternative._redArg._lam_4", erased = [3])]
pub fn elog_alternative_lam_4(exc: Obj, state: Obj, bind: Obj, x: Obj, y: Obj) -> Obj {
    let k = elog_alt_k0_pap(y).into_obj();
    let handler = elog_or_else_k2_pap(state, bind, k).into_obj();
    apply(&inst_field(&exc, 1), vec![Obj::boxed(0), x, handler])
}

/// `Lake.ELog.alternative._redArg._lam_0`: `fun _ => y ()`.
#[lean_obj::lean_export("Lake.ELog.alternative._redArg._lam_0")]
pub fn elog_alternative_lam_0(y: Obj, _u: Obj) -> Obj {
    apply(&y, vec![Obj::boxed(0)])
}

// ----- `LogT` and `ELogT` (`StateT Log m` and `EStateT Log.Pos Log m`): running, replaying
// and taking the log, over the instances the caller passes.

lean_obj::import! {
    pap fn replay_k_pap(logger: Obj) -> lean_obj::closure::Closure = "l_Lake_Log_replay___redArg___lam__0" / 3;
    pap fn monad_log_error_k_pap(failure: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLog_error___redArg___lam__0" / 2;
    pap fn run_prime_k_pap() -> lean_obj::closure::Closure = "l_Lake_LogT_run_x27___redArg___lam__0___boxed" / 1;
    pap fn to_prod_pap(e1: Obj, e2: Obj, e3: Obj) -> lean_obj::closure::Closure = "l_Lake_EResult_toProd" / 4;
    pap fn to_prod_q_pap(e1: Obj, e2: Obj, e3: Obj) -> lean_obj::closure::Closure = "l_Lake_EResult_toProd_x3f" / 4;
    pap fn to_except_pap(e1: Obj, e2: Obj, e3: Obj) -> lean_obj::closure::Closure = "l_Lake_EResult_toExcept___boxed" / 4;
    pap fn result_q_pap(e1: Obj, e2: Obj, e3: Obj) -> lean_obj::closure::Closure = "l_Lake_EResult_result_x3f___boxed" / 4;
    pap fn take_and_run_k0_pap(pure: Obj, set: Obj, bind: Obj) -> lean_obj::closure::Closure = "l_Lake_LogT_takeAndRun___redArg___lam__0" / 4;
    pap fn take_and_run_k1_pap(pure: Obj, a: Obj) -> lean_obj::closure::Closure = "l_Lake_LogT_takeAndRun___redArg___lam__1" / 3;
    pap fn take_and_run_k2_pap(x: Obj, lift: Obj, bind: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_LogT_takeAndRun___redArg___lam__2" / 5;
    pap fn log_t_replay_k2_pap(pure: Obj, zero: Obj, bind: Obj, monad: Obj, step: Obj) -> lean_obj::closure::Closure = "l_Lake_LogT_replayLog___redArg___lam__2___boxed" / 6;
    pap fn catch_log_k0_pap(f: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_catchLog___redArg___lam__0" / 2;
    pap fn catch_log_k1_pap(pure: Obj, bind: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_catchLog___redArg___lam__1" / 4;
    pap fn e_take_and_run_k0_pap(exc: Obj, e: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_takeAndRun___redArg___lam__0" / 3;
    pap fn e_take_and_run_k1_pap(pure: Obj, a: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_takeAndRun___redArg___lam__1" / 3;
    pap fn e_take_and_run_k2_pap(pure: Obj, set: Obj, bind: Obj, exc: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_takeAndRun___redArg___lam__2" / 5;
    pap fn e_take_and_run_k3_pap(x: Obj, lift: Obj, bind: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_takeAndRun___redArg___lam__3" / 5;
    pap fn e_replay_k0_pap(m_app: Obj, pure: Obj, zero: Obj, seq_right: Obj, monad: Obj, step: Obj, fail_k: Obj, step2: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_replayLog___redArg___lam__0___boxed" / 9;
    pap fn e_replay_k3_pap(pure: Obj, a: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_replayLog___redArg___lam__3" / 3;
    pap fn e_replay_q_k0_pap(a: Obj, pure: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_replayLog_x3f___redArg___lam__0" / 3;
    pap fn e_replay_q_k1_pap(pure: Obj, zero: Obj, seq_right: Obj, monad: Obj, step: Obj, none_k: Obj, step2: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_replayLog_x3f___redArg___lam__1___boxed" / 8;
    pap fn e_replay_q_k2_pap(pure: Obj) -> lean_obj::closure::Closure = "l_Lake_ELogT_replayLog_x3f___redArg___lam__2" / 2;
}

/// `log.entries.forM step` in the monad (`foldlM` from the start; `pure ()` when empty).
fn replay_entries(monad: &Obj, step: Obj, log: Obj) -> Obj {
    let entries = LArray::<Obj>::from_obj(log);
    let n = entries.len();
    if n == 0 {
        return pure_unit(monad);
    }
    slean_init::core_data::init::data::array::basic::array_foldl_m_unsafe_fold(
        MonadInst::from_obj(monad.clone()),
        step,
        entries,
        0,
        n,
        Obj::boxed(0),
    )
}

/// `Lake.Log.replay log`: each entry logged with the monad's `logger`.
#[lean_obj::lean_export("Lake.Log.replay", erased = [0], red_arg(x1, x2, x3))]
pub fn log_replay(monad: MonadInst<Obj>, logger: Obj, log: Obj) -> Obj {
    replay_entries(monad.as_obj(), replay_k_pap(logger).into_obj(), log)
}

/// `Lake.Log.replay._redArg._lam_0`: `fun _ e => logger.logEntry e`.
#[lean_obj::lean_export("Lake.Log.replay._redArg._lam_0")]
pub fn log_replay_lam_0(logger: Obj, _acc: Obj, e: Obj) -> Obj {
    apply(&logger, vec![e])
}

/// `Lake.MonadLog.error msg`: `logError msg *> failure`.
#[lean_obj::lean_export("Lake.MonadLog.error", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn monad_log_error(
    alt: lean_types::init::control::basic::Alternative<Obj>,
    logger: Obj,
    msg: LString,
) -> Obj {
    let applicative = inst_field(alt.as_obj(), 0);
    let failure = inst_field(alt.as_obj(), 1);
    let seq_right = inst_field(&applicative, 4);
    let x = apply(&logger, vec![entry(3, msg)]);
    apply(
        &seq_right,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            x,
            monad_log_error_k_pap(failure).into_obj(),
        ],
    )
}

/// `Lake.MonadLog.error._redArg._lam_0`: `fun _ => failure`.
#[lean_obj::lean_export("Lake.MonadLog.error._redArg._lam_0")]
pub fn monad_log_error_lam_0(failure: Obj, _u: Obj) -> Obj {
    apply(&failure, vec![Obj::boxed(0)])
}

/// `Lake.LogT.run self log`: `StateT.run self log`.
#[lean_obj::lean_export("Lake.LogT.run", erased = [0, 1], red_arg(x2, x3))]
pub fn log_t_run(x: Obj, log: Obj) -> Obj {
    apply(&x, vec![log])
}

/// `f <$> (x log)` with a `Functor` instance's `map`.
fn map_run(functor: &Obj, f: Obj, x: Obj, log: Obj) -> Obj {
    let r = apply(&x, vec![log]);
    apply(
        &inst_field(functor, 0),
        vec![Obj::boxed(0), Obj::boxed(0), f, r],
    )
}

fn erased3() -> (Obj, Obj, Obj) {
    (Obj::boxed(0), Obj::boxed(0), Obj::boxed(0))
}

/// `Lake.LogT.run' self log`: `Prod.fst <$> self log`.
#[lean_obj::lean_export("Lake.LogT.run'", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn log_t_run_prime(functor: lean_types::init::prelude::Functor<Obj>, x: Obj, log: Obj) -> Obj {
    map_run(functor.as_obj(), run_prime_k_pap().into_obj(), x, log)
}

/// `Lake.LogT.run'._redArg._lam_0`: `Prod.fst`.
#[lean_obj::lean_export("Lake.LogT.run'._redArg._lam_0", boxed)]
pub fn log_t_run_prime_lam_0(p: &Obj) -> Obj {
    inst_field(p, 0)
}

/// `Lake.ELogT.run self log`: `EStateT.run log self`.
#[lean_obj::lean_export("Lake.ELogT.run", erased = [0, 1], red_arg(x2, x3))]
pub fn elog_t_run(x: Obj, log: Obj) -> Obj {
    apply(&x, vec![log])
}

/// `Lake.ELogT.run' self log`: `EResult.toExcept <$> self log`.
#[lean_obj::lean_export("Lake.ELogT.run'", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn elog_t_run_prime(functor: lean_types::init::prelude::Functor<Obj>, x: Obj, log: Obj) -> Obj {
    let (a, b, c) = erased3();
    map_run(functor.as_obj(), to_except_pap(a, b, c).into_obj(), x, log)
}

/// `Lake.ELogT.toLogT self`: `fun log => EResult.toProd <$> self log`.
#[lean_obj::lean_export("Lake.ELogT.toLogT", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn elog_t_to_log_t(functor: lean_types::init::prelude::Functor<Obj>, x: Obj, log: Obj) -> Obj {
    let (a, b, c) = erased3();
    map_run(functor.as_obj(), to_prod_pap(a, b, c).into_obj(), x, log)
}

/// `Lake.ELogT.toLogT? self`: `fun log => EResult.toProd? <$> self log`.
#[lean_obj::lean_export("Lake.ELogT.toLogT?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn elog_t_to_log_t_q(
    functor: lean_types::init::prelude::Functor<Obj>,
    x: Obj,
    log: Obj,
) -> Obj {
    let (a, b, c) = erased3();
    map_run(functor.as_obj(), to_prod_q_pap(a, b, c).into_obj(), x, log)
}

/// `Lake.ELogT.run? self log`: `EResult.toProd? <$> self log`.
#[lean_obj::lean_export("Lake.ELogT.run?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn elog_t_run_q(functor: lean_types::init::prelude::Functor<Obj>, x: Obj, log: Obj) -> Obj {
    let (a, b, c) = erased3();
    map_run(functor.as_obj(), to_prod_q_pap(a, b, c).into_obj(), x, log)
}

/// `Lake.ELogT.run?' self log`: `EResult.result? <$> self log`.
#[lean_obj::lean_export("Lake.ELogT.run?'", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn elog_t_run_q_prime(
    functor: lean_types::init::prelude::Functor<Obj>,
    x: Obj,
    log: Obj,
) -> Obj {
    let (a, b, c) = erased3();
    map_run(functor.as_obj(), result_q_pap(a, b, c).into_obj(), x, log)
}

/// `Lake.LogT.takeAndRun self`: `self` run on the log taken from the state, which then gets the
/// resulting log.
#[lean_obj::lean_export("Lake.LogT.takeAndRun", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x7))]
pub fn log_t_take_and_run(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    _fin: &lean_types::init::control::except::MonadFinally<Obj>,
    x: Obj,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let set = inst_field(state.as_obj(), 1);
    let taken = modify_get(state.as_obj(), take_log_k_pap());
    let k0 = take_and_run_k0_pap(m.pure, set, m.bind.clone()).into_obj();
    let k2 = take_and_run_k2_pap(x, lift.into_obj(), m.bind.clone(), k0).into_obj();
    bind_with(&m.bind, taken, k2)
}

/// `Lake.LogT.takeAndRun._redArg._lam_2`: `fun log => liftM (self log) >>= k`.
#[lean_obj::lean_export("Lake.LogT.takeAndRun._redArg._lam_2")]
pub fn log_t_take_and_run_lam_2(x: Obj, lift: Obj, bind: Obj, k: Obj, log: Obj) -> Obj {
    let r = apply(&lift, vec![Obj::boxed(0), apply(&x, vec![log])]);
    bind_with(&bind, r, k)
}

/// `Lake.LogT.takeAndRun._redArg._lam_0`: `fun (a, log) => set log >>= fun _ => pure a`.
#[lean_obj::lean_export("Lake.LogT.takeAndRun._redArg._lam_0")]
pub fn log_t_take_and_run_lam_0(pure: Obj, set: Obj, bind: Obj, p: Obj) -> Obj {
    let (a, log) = (inst_field(&p, 0), inst_field(&p, 1));
    let k = take_and_run_k1_pap(pure, a).into_obj();
    bind_with(&bind, apply(&set, vec![log]), k)
}

/// `Lake.LogT.takeAndRun._redArg._lam_1`: `fun _ => pure a`.
#[lean_obj::lean_export("Lake.LogT.takeAndRun._redArg._lam_1")]
pub fn log_t_take_and_run_lam_1(pure: Obj, a: Obj, _u: Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), a])
}

/// `Lake.LogT.replayLog self`: `self` run on an empty log, whose entries are then replayed to
/// the monad's `logger`.
#[lean_obj::lean_export("Lake.LogT.replayLog", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn log_t_replay_log(
    monad: MonadInst<Obj>,
    logger: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    x: Obj,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let step = replay_k_pap(logger).into_obj();
    let r = apply(
        lift.as_obj(),
        vec![Obj::boxed(0), apply(&x, vec![log_empty()])],
    );
    let k = log_t_replay_k2_pap(
        m.pure,
        Obj::boxed(0),
        m.bind.clone(),
        monad.into_obj(),
        step,
    )
    .into_obj();
    bind_with(&m.bind, r, k)
}

/// `Lake.LogT.replayLog._redArg._lam_2`: `fun (a, log) => log.replay *> pure a`.
#[lean_obj::lean_export("Lake.LogT.replayLog._redArg._lam_2", boxed)]
pub fn log_t_replay_log_lam_2(
    pure: Obj,
    _zero: &Obj,
    bind: Obj,
    monad: Obj,
    step: Obj,
    p: Obj,
) -> Obj {
    let (a, log) = (inst_field(&p, 0), inst_field(&p, 1));
    let k = take_and_run_k1_pap(pure, a).into_obj();
    bind_with(&bind, replay_entries(&monad, step, log), k)
}

/// `Lake.ELogT.catchLog f self`: on an error at `errPos`, `f` on the log from `errPos` (taken
/// out of the state).
#[lean_obj::lean_export("Lake.ELogT.catchLog", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn elog_t_catch_log(monad: MonadInst<Obj>, f: Obj, x: Obj, log: Obj) -> Obj {
    let m = monad_parts(monad.as_obj());
    let k0 = catch_log_k0_pap(f).into_obj();
    let r = apply(&x, vec![log]);
    bind_with(
        &m.bind,
        r,
        catch_log_k1_pap(m.pure, m.bind.clone(), k0).into_obj(),
    )
}

/// `Lake.ELogT.catchLog._redArg._lam_0`: `fun (taken, log) => f taken log`.
#[lean_obj::lean_export("Lake.ELogT.catchLog._redArg._lam_0")]
pub fn elog_t_catch_log_lam_0(f: Obj, p: Obj) -> Obj {
    apply(&f, vec![inst_field(&p, 0), inst_field(&p, 1)])
}

/// `Lake.ELogT.catchLog._redArg._lam_1`: `(a, log)` on success; on an error at `pos`, the log
/// split there handed to `k`.
#[lean_obj::lean_export("Lake.ELogT.catchLog._redArg._lam_1")]
pub fn elog_t_catch_log_lam_1(pure: Obj, bind: Obj, k: Obj, r: Obj) -> Obj {
    let c = r.ctor().expect("an EResult");
    let (x, log) = (c.field(0).clone(), c.field(1).clone());
    if c.tag() == 0 {
        return apply(
            &pure,
            vec![Obj::boxed(0), Obj::new_ctor(0, [x, log], 0).finish()],
        );
    }
    let taken = log_take_from(&log, x.clone());
    let rest = log_drop_from(log, &x);
    let split = apply(
        &pure,
        vec![Obj::boxed(0), Obj::new_ctor(0, [taken, rest], 0).finish()],
    );
    bind_with(&bind, split, k)
}

/// `Lake.ELogT.takeAndRun self`: `self` run on the log taken from the state; the state gets the
/// resulting log, and an error position is rethrown.
#[lean_obj::lean_export("Lake.ELogT.takeAndRun", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7))]
pub fn elog_t_take_and_run(
    monad: MonadInst<Obj>,
    state: MonadStateOf<Obj>,
    exc: MonadExceptOf<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    x: Obj,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let set = inst_field(state.as_obj(), 1);
    let taken = modify_get(state.as_obj(), take_log_k_pap());
    let k2 = e_take_and_run_k2_pap(m.pure, set, m.bind.clone(), exc.into_obj()).into_obj();
    let k3 = e_take_and_run_k3_pap(x, lift.into_obj(), m.bind.clone(), k2).into_obj();
    bind_with(&m.bind, taken, k3)
}

/// `Lake.ELogT.takeAndRun._redArg._lam_3`: `fun log => liftM (self log) >>= k`.
#[lean_obj::lean_export("Lake.ELogT.takeAndRun._redArg._lam_3")]
pub fn elog_t_take_and_run_lam_3(x: Obj, lift: Obj, bind: Obj, k: Obj, log: Obj) -> Obj {
    let r = apply(&lift, vec![Obj::boxed(0), apply(&x, vec![log])]);
    bind_with(&bind, r, k)
}

/// `Lake.ELogT.takeAndRun._redArg._lam_2`: `set log`, then `return a` or `throw e`.
#[lean_obj::lean_export("Lake.ELogT.takeAndRun._redArg._lam_2")]
pub fn elog_t_take_and_run_lam_2(pure: Obj, set: Obj, bind: Obj, exc: Obj, r: Obj) -> Obj {
    let c = r.ctor().expect("an EResult");
    let (x, log) = (c.field(0).clone(), c.field(1).clone());
    let k = if c.tag() == 0 {
        e_take_and_run_k1_pap(pure, x).into_obj()
    } else {
        e_take_and_run_k0_pap(exc, x).into_obj()
    };
    bind_with(&bind, apply(&set, vec![log]), k)
}

/// `Lake.ELogT.takeAndRun._redArg._lam_1`: `fun _ => pure a`.
#[lean_obj::lean_export("Lake.ELogT.takeAndRun._redArg._lam_1")]
pub fn elog_t_take_and_run_lam_1(pure: Obj, a: Obj, _u: Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), a])
}

/// `Lake.ELogT.takeAndRun._redArg._lam_0`: `fun _ => throw e`.
#[lean_obj::lean_export("Lake.ELogT.takeAndRun._redArg._lam_0")]
pub fn elog_t_take_and_run_lam_0(exc: Obj, e: Obj, _u: Obj) -> Obj {
    apply(&inst_field(&exc, 0), vec![Obj::boxed(0), e])
}

/// `Lake.ELogT.replayLog self`: `self` run on an empty log, whose entries are then replayed to
/// the monad's `logger`; an error becomes `failure`.
#[lean_obj::lean_export("Lake.ELogT.replayLog", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7))]
pub fn elog_t_replay_log(
    alt: lean_types::init::control::basic::Alternative<Obj>,
    monad: MonadInst<Obj>,
    logger: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    x: Obj,
) -> Obj {
    let alt = alt.into_obj();
    let alt_app = inst_field(&alt, 0);
    let m = monad_parts(monad.as_obj());
    let (alt_pure, seq_right) = (inst_field(&alt_app, 1), inst_field(&alt_app, 4));
    let step = replay_k_pap(logger).into_obj();
    let fail_k = monad_log_error_k_pap(inst_field(&alt, 1)).into_obj();
    let r = apply(
        lift.as_obj(),
        vec![Obj::boxed(0), apply(&x, vec![log_empty()])],
    );
    let k = e_replay_k0_pap(
        m.applicative,
        alt_pure,
        Obj::boxed(0),
        seq_right,
        monad.into_obj(),
        step.clone(),
        fail_k,
        step,
    )
    .into_obj();
    bind_with(&m.bind, r, k)
}

/// `Lake.ELogT.replayLog._redArg._lam_0`: the log replayed, then `pure a` or `failure`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.ELogT.replayLog._redArg._lam_0", boxed)]
pub fn elog_t_replay_log_lam_0(
    m_app: Obj,
    pure: Obj,
    _zero: &Obj,
    seq_right: Obj,
    monad: Obj,
    step: Obj,
    fail_k: Obj,
    step2: Obj,
    r: Obj,
) -> Obj {
    let _ = m_app;
    let c = r.ctor().expect("an EResult");
    let (x, log) = (c.field(0).clone(), c.field(1).clone());
    let (replayed, k) = if c.tag() == 0 {
        (
            replay_entries(&monad, step, log),
            e_replay_k3_pap(pure, x).into_obj(),
        )
    } else {
        (replay_entries(&monad, step2, log), fail_k)
    };
    apply(&seq_right, vec![Obj::boxed(0), Obj::boxed(0), replayed, k])
}

/// `Lake.ELogT.replayLog._redArg._lam_3`: `fun _ => pure a`.
#[lean_obj::lean_export("Lake.ELogT.replayLog._redArg._lam_3")]
pub fn elog_t_replay_log_lam_3(pure: Obj, a: Obj, _u: Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), a])
}

/// `Lake.ELogT.replayLog? self`: as `replayLog`, an error becoming `none`.
#[lean_obj::lean_export("Lake.ELogT.replayLog?", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn elog_t_replay_log_q(
    monad: MonadInst<Obj>,
    logger: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    x: Obj,
) -> Obj {
    let m = monad_parts(monad.as_obj());
    let seq_right = inst_field(&m.applicative, 4);
    let step = replay_k_pap(logger).into_obj();
    let r = apply(
        lift.as_obj(),
        vec![Obj::boxed(0), apply(&x, vec![log_empty()])],
    );
    let none_k = e_replay_q_k2_pap(m.pure.clone()).into_obj();
    let k = e_replay_q_k1_pap(
        m.pure,
        Obj::boxed(0),
        seq_right,
        monad.into_obj(),
        step.clone(),
        none_k,
        step,
    )
    .into_obj();
    bind_with(&m.bind, r, k)
}

/// `Lake.ELogT.replayLog?._redArg._lam_1`: the log replayed, then `pure (some a)` or `pure
/// none`.
#[lean_obj::lean_export("Lake.ELogT.replayLog?._redArg._lam_1", boxed)]
pub fn elog_t_replay_log_q_lam_1(
    pure: Obj,
    _zero: &Obj,
    seq_right: Obj,
    monad: Obj,
    step: Obj,
    none_k: Obj,
    step2: Obj,
    r: Obj,
) -> Obj {
    let c = r.ctor().expect("an EResult");
    let (x, log) = (c.field(0).clone(), c.field(1).clone());
    let (replayed, k) = if c.tag() == 0 {
        (
            replay_entries(&monad, step, log),
            e_replay_q_k0_pap(x, pure).into_obj(),
        )
    } else {
        (replay_entries(&monad, step2, log), none_k)
    };
    apply(&seq_right, vec![Obj::boxed(0), Obj::boxed(0), replayed, k])
}

/// `Lake.ELogT.replayLog?._redArg._lam_0`: `fun _ => pure (some a)`.
#[lean_obj::lean_export("Lake.ELogT.replayLog?._redArg._lam_0")]
pub fn elog_t_replay_log_q_lam_0(a: Obj, pure: Obj, _u: Obj) -> Obj {
    apply(
        &pure,
        vec![Obj::boxed(0), Obj::new_ctor(1, [a], 0).finish()],
    )
}

/// `Lake.ELogT.replayLog?._redArg._lam_2`: `fun _ => pure none`.
#[lean_obj::lean_export("Lake.ELogT.replayLog?._redArg._lam_2")]
pub fn elog_t_replay_log_q_lam_2(pure: Obj, _u: Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), Obj::boxed(0)])
}

// ----- Loggers, the logging monads' instances and runners

lean_obj::import! {
    pap fn log_to_stream_pap(e: Obj, out: Obj, min_lv: Obj, use_ansi: Obj) -> lean_obj::closure::Closure = "l_Lake_logToStream___boxed" / 5;
    pap fn out_stream_log_entry_pap(out: Obj, e: Obj, min_lv: Obj, ansi_mode: Obj) -> lean_obj::closure::Closure = "l_Lake_OutStream_logEntry___boxed" / 5;
    pap fn config_logger_k_pap(out: Obj, min_lv: Obj, use_ansi: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_LogConfig_getLogger___redArg___lam__0___boxed" / 5;
    pap fn out_get_logger_k_pap(out: Obj, min_lv: Obj, use_ansi: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_OutStream_getLogger___redArg___lam__0___boxed" / 5;
    pap fn stream_k_pap(out: Obj, min_lv: Obj, use_ansi: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLog_stream___redArg___lam__0___boxed" / 5;
    pap fn out_logger_k_pap(out: Obj, min_lv: Obj, ansi_mode: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_OutStream_logger___redArg___lam__0___boxed" / 5;
    pap fn stdout_k_pap(out: Obj, min_lv: Obj, ansi_mode: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLog_stdout___redArg___lam__0___boxed" / 5;
    pap fn of_monad_lift_k_pap(methods: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLog_instOfMonadLift___redArg___lam__0" / 3;
    pap fn log_t_inhabited_k_pap(pure: Obj, default: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLogT_instInhabitedOfPure___redArg___lam__0___boxed" / 3;
    pap fn log_t_monad_log_k1_pap(monad: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__1___boxed" / 4;
    pap fn log_t_monad_log_k0_pap(e: Obj, lift: Obj) -> lean_obj::closure::Closure = "l_Lake_MonadLogT_instMonadLogOfMonadOfMonadLiftT___redArg___lam__0" / 3;
    pap fn logger_io_k_pap(out: Obj, min_lv: Obj, use_ansi: Obj) -> lean_obj::closure::Closure = "l_Lake_LoggerIO_toBaseIO___redArg___lam__0___boxed" / 5;
    pap fn capture_k_pap(r: Obj) -> lean_obj::closure::Closure = "l_Lake_LoggerIO_captureLog___redArg___lam__0___boxed" / 3;
}

fn boxed_u8(b: u8) -> Obj {
    Obj::boxed(b as usize)
}

/// The output stream and whether it gets ANSI codes (`(← out.get)`, `ansiMode.isEnabled`).
fn stream_and_ansi(out: &Obj, ansi_mode: u8) -> (Obj, u8) {
    let s = out_stream_get(out);
    let use_ansi = ansi_mode_is_enabled(s.clone(), ansi_mode) as u8;
    (s.into_obj(), use_ansi)
}

/// `liftM (logToStream e out minLv useAnsi)`.
fn lift_log_to_stream(out: Obj, min_lv: u8, use_ansi: u8, lift: Obj, e: Obj) -> Obj {
    let act = log_to_stream_pap(e, out, boxed_u8(min_lv), boxed_u8(use_ansi)).into_obj();
    apply(&lift, vec![Obj::boxed(0), act])
}

/// `Lake.LogConfig.getLogger cfg`: `cfg.out.getLogger cfg.outLv cfg.ansiMode`.
#[lean_obj::lean_export("Lake.LogConfig.getLogger", erased = [0], world, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn log_config_get_logger(
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    cfg: &Obj,
) -> Obj {
    let lift = lift.into_obj();
    let c = cfg.ctor().expect("a LogConfig");
    let (out_lv, ansi_mode) = (c.u8(1), c.u8(2));
    let (s, use_ansi) = stream_and_ansi(c.field(0), ansi_mode);
    config_logger_k_pap(s, boxed_u8(out_lv), boxed_u8(use_ansi), lift).into_obj()
}

/// `Lake.LogConfig.getLogger._redArg._lam_0`: the logger's `logEntry`.
#[lean_obj::lean_export("Lake.LogConfig.getLogger._redArg._lam_0", boxed)]
pub fn log_config_get_logger_lam_0(out: Obj, min_lv: u8, use_ansi: u8, lift: Obj, e: Obj) -> Obj {
    lift_log_to_stream(out, min_lv, use_ansi, lift, e)
}

/// `Lake.OutStream.getLogger out minLv ansiMode`: `.stream (← out.get) minLv useAnsi`.
#[lean_obj::lean_export("Lake.OutStream.getLogger", erased = [0], world, boxed, red_arg(x1, x2 borrowed, x3, x4, void), red_arg_boxed)]
pub fn out_stream_get_logger(
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    out: &Obj,
    min_lv: u8,
    ansi_mode: u8,
) -> Obj {
    let lift = lift.into_obj();
    let (s, use_ansi) = stream_and_ansi(out, ansi_mode);
    out_get_logger_k_pap(s, boxed_u8(min_lv), boxed_u8(use_ansi), lift).into_obj()
}

/// `Lake.OutStream.getLogger._redArg._lam_0`: the logger's `logEntry`.
#[lean_obj::lean_export("Lake.OutStream.getLogger._redArg._lam_0", boxed)]
pub fn out_stream_get_logger_lam_0(out: Obj, min_lv: u8, use_ansi: u8, lift: Obj, e: Obj) -> Obj {
    lift_log_to_stream(out, min_lv, use_ansi, lift, e)
}

/// `Lake.MonadLog.stream out minLv useAnsi`: `logEntry e := logToStream e out minLv useAnsi`.
#[lean_obj::lean_export("Lake.MonadLog.stream", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
pub fn monad_log_stream(
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    out: lean_types::init::system::io::Stream,
    min_lv: u8,
    use_ansi: bool,
) -> Obj {
    stream_k_pap(
        out.into_obj(),
        boxed_u8(min_lv),
        boxed_u8(use_ansi as u8),
        lift.into_obj(),
    )
    .into_obj()
}

/// `Lake.MonadLog.stream._redArg._lam_0`.
#[lean_obj::lean_export("Lake.MonadLog.stream._redArg._lam_0", boxed)]
pub fn monad_log_stream_lam_0(out: Obj, min_lv: u8, use_ansi: u8, lift: Obj, e: Obj) -> Obj {
    lift_log_to_stream(out, min_lv, use_ansi, lift, e)
}

/// `liftM (out.logEntry e minLv ansiMode)`.
fn lift_out_log_entry(out: Obj, min_lv: u8, ansi_mode: u8, lift: Obj, e: Obj) -> Obj {
    let act = out_stream_log_entry_pap(out, e, boxed_u8(min_lv), boxed_u8(ansi_mode)).into_obj();
    apply(&lift, vec![Obj::boxed(0), act])
}

/// `Lake.OutStream.logger out minLv ansiMode`: `logEntry e := out.logEntry e minLv ansiMode`.
#[lean_obj::lean_export("Lake.OutStream.logger", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
pub fn out_stream_logger(
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    out: Obj,
    min_lv: u8,
    ansi_mode: u8,
) -> Obj {
    out_logger_k_pap(out, boxed_u8(min_lv), boxed_u8(ansi_mode), lift.into_obj()).into_obj()
}

/// `Lake.OutStream.logger._redArg._lam_0`.
#[lean_obj::lean_export("Lake.OutStream.logger._redArg._lam_0", boxed)]
pub fn out_stream_logger_lam_0(out: Obj, min_lv: u8, ansi_mode: u8, lift: Obj, e: Obj) -> Obj {
    lift_out_log_entry(out, min_lv, ansi_mode, lift, e)
}

/// `Lake.MonadLog.stdout minLv ansiMode`: `OutStream.stdout.logger minLv ansiMode`.
#[lean_obj::lean_export("Lake.MonadLog.stdout", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
pub fn monad_log_stdout(
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    min_lv: u8,
    ansi_mode: u8,
) -> Obj {
    stdout_k_pap(
        Obj::boxed(0),
        boxed_u8(min_lv),
        boxed_u8(ansi_mode),
        lift.into_obj(),
    )
    .into_obj()
}

/// `Lake.MonadLog.stderr minLv ansiMode`: `OutStream.stderr.logger minLv ansiMode`.
#[lean_obj::lean_export("Lake.MonadLog.stderr", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
pub fn monad_log_stderr(
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    min_lv: u8,
    ansi_mode: u8,
) -> Obj {
    stdout_k_pap(
        Obj::boxed(1),
        boxed_u8(min_lv),
        boxed_u8(ansi_mode),
        lift.into_obj(),
    )
    .into_obj()
}

/// `Lake.MonadLog.stdout._redArg._lam_0` (also `stderr`'s).
#[lean_obj::lean_export("Lake.MonadLog.stdout._redArg._lam_0", boxed)]
pub fn monad_log_stdout_lam_0(out: Obj, min_lv: u8, ansi_mode: u8, lift: Obj, e: Obj) -> Obj {
    lift_out_log_entry(out, min_lv, ansi_mode, lift, e)
}

/// `Lake.MonadLogT.adaptMethods f self`: `ReaderT.adapt f self`.
#[lean_obj::lean_export("Lake.MonadLogT.adaptMethods", erased = [0, 1, 2, 3], boxed, red_arg(x5, x6, x7 borrowed), red_arg_boxed)]
pub fn monad_log_t_adapt_methods(_monad: &MonadInst<Obj>, f: Obj, x: Obj, methods: &Obj) -> Obj {
    let m = apply(&f, vec![methods.clone()]);
    apply(&x, vec![m])
}

/// `Lake.MonadLogT.ignoreLog self`: `self.run MonadLog.nop`.
#[lean_obj::lean_export("Lake.MonadLogT.ignoreLog", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn monad_log_t_ignore_log(pure: lean_types::init::prelude::Pure<Obj>, x: Obj) -> Obj {
    apply(&x, vec![nop_k_pap(pure.into_obj()).into_obj()])
}

/// `Lake.MonadLog.instInhabitedOfPure`: `⟨MonadLog.nop⟩`.
#[lean_obj::lean_export("Lake.MonadLog.instInhabitedOfPure", erased = [0], red_arg(x1))]
pub fn monad_log_inst_inhabited_of_pure(
    pure: lean_types::init::prelude::Pure<Obj>,
) -> lean_types::init::prelude::Inhabited<Obj> {
    lean_types::init::prelude::Inhabited::from_obj(nop_k_pap(pure.into_obj()).into_obj())
}

/// `Lake.MonadLog.instOfMonadLift`: `methods.lift`.
#[lean_obj::lean_export("Lake.MonadLog.instOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn monad_log_inst_of_monad_lift(
    lift: lean_types::init::prelude::MonadLift<Obj>,
    methods: Obj,
) -> Obj {
    of_monad_lift_k_pap(methods, lift.into_obj()).into_obj()
}

/// `Lake.MonadLog.instOfMonadLift._redArg._lam_0`: `fun e => liftM (methods.logEntry e)`.
#[lean_obj::lean_export("Lake.MonadLog.instOfMonadLift._redArg._lam_0")]
pub fn monad_log_inst_of_monad_lift_lam_0(methods: Obj, lift: Obj, e: Obj) -> Obj {
    let x = apply(&methods, vec![e]);
    apply(&lift, vec![Obj::boxed(0), x])
}

/// `Lake.MonadLogT.instInhabitedOfPure`: `⟨fun _ => pure default⟩`.
#[lean_obj::lean_export("Lake.MonadLogT.instInhabitedOfPure", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn monad_log_t_inst_inhabited_of_pure(
    pure: lean_types::init::prelude::Pure<Obj>,
    default: lean_types::init::prelude::Inhabited<Obj>,
) -> lean_types::init::prelude::Inhabited<Obj> {
    let k = log_t_inhabited_k_pap(pure.into_obj(), default.into_obj());
    lean_types::init::prelude::Inhabited::from_obj(k.into_obj())
}

/// `Lake.MonadLogT.instInhabitedOfPure._redArg._lam_0`.
#[lean_obj::lean_export("Lake.MonadLogT.instInhabitedOfPure._redArg._lam_0", boxed)]
pub fn monad_log_t_inst_inhabited_of_pure_lam_0(pure: Obj, default: Obj, _methods: &Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), default])
}

/// `Lake.MonadLogT.instMonadLogOfMonadOfMonadLiftT`: `logEntry e := do (← read).logEntry e`.
#[lean_obj::lean_export("Lake.MonadLogT.instMonadLogOfMonadOfMonadLiftT", erased = [0, 1], red_arg(x2, x3))]
pub fn monad_log_t_inst_monad_log(
    monad: MonadInst<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
) -> Obj {
    log_t_monad_log_k1_pap(monad.into_obj(), lift.into_obj()).into_obj()
}

/// `Lake.MonadLogT.instMonadLogOfMonadOfMonadLiftT._redArg._lam_1`.
#[lean_obj::lean_export("Lake.MonadLogT.instMonadLogOfMonadOfMonadLiftT._redArg._lam_1", boxed)]
pub fn monad_log_t_inst_monad_log_lam_1(monad: Obj, lift: Obj, e: Obj, methods: &Obj) -> Obj {
    let m = monad_parts(&monad);
    let read = apply(&m.pure, vec![Obj::boxed(0), methods.clone()]);
    bind_with(&m.bind, read, log_t_monad_log_k0_pap(e, lift).into_obj())
}

/// `Lake.MonadLogT.instMonadLogOfMonadOfMonadLiftT._redArg._lam_0`.
#[lean_obj::lean_export("Lake.MonadLogT.instMonadLogOfMonadOfMonadLiftT._redArg._lam_0")]
pub fn monad_log_t_inst_monad_log_lam_0(e: Obj, lift: Obj, methods: Obj) -> Obj {
    let x = apply(&methods, vec![e]);
    apply(&lift, vec![Obj::boxed(0), x])
}

/// `Lake.instMonadLogELogTOfMonad`: `.ofMonadState` (over `EStateT`'s state instance).
#[lean_obj::lean_export("Lake.instMonadLogELogTOfMonad", erased = [0], red_arg(x1))]
pub fn inst_monad_log_elog_t_of_monad(monad: MonadInst<Obj>) -> Obj {
    let pure = inst_field(&inst_field(monad.as_obj(), 0), 1);
    let state = crate::util::e_state_t::inst_monad_state_of_of_pure(
        lean_types::init::prelude::Pure::from_obj(pure),
    );
    push_log_entry_pap(Obj::boxed(0), state).into_obj()
}

/// `Lake.instMonadLogLogTOfMonad`: `.ofMonadState` (over `StateT`'s state instance).
#[lean_obj::lean_export("Lake.instMonadLogLogTOfMonad", erased = [0], red_arg(x1))]
pub fn inst_monad_log_log_t_of_monad(monad: MonadInst<Obj>) -> Obj {
    let state =
        slean_init::core_data::init::control::state::inst_monad_state_of_state_t_of_monad(monad);
    push_log_entry_pap(Obj::boxed(0), state.into_obj()).into_obj()
}

/// The `EStateT Log.Pos Log m` instances `ELog`'s helpers take.
fn elog_t_instances(
    monad: MonadInst<Obj>,
) -> (MonadInst<Obj>, MonadStateOf<Obj>, MonadExceptOf<Obj>) {
    let pure = inst_field(&inst_field(monad.as_obj(), 0), 1);
    let state = MonadStateOf::from_obj(crate::util::e_state_t::inst_monad_state_of_of_pure(
        lean_types::init::prelude::Pure::from_obj(pure),
    ));
    let exc = MonadExceptOf::from_obj(crate::util::e_state_t::inst_monad_except_of_of_monad(
        monad.clone(),
    ));
    (crate::util::e_state_t::inst_monad(monad), state, exc)
}

/// `Lake.instMonadErrorELogTOfMonad`: `ELog.monadError`.
#[lean_obj::lean_export("Lake.instMonadErrorELogTOfMonad", erased = [0], red_arg(x1))]
pub fn inst_monad_error_elog_t_of_monad(monad: MonadInst<Obj>) -> Obj {
    let logger = inst_monad_log_elog_t_of_monad(monad.clone());
    let (m, state, exc) = elog_t_instances(monad);
    elog_monad_error(m, logger, state, exc)
}

/// `Lake.instAlternativeELogTOfMonad`: `ELog.alternative`.
#[lean_obj::lean_export("Lake.instAlternativeELogTOfMonad", erased = [0], red_arg(x1))]
pub fn inst_alternative_elog_t_of_monad(
    monad: MonadInst<Obj>,
) -> lean_types::init::control::basic::Alternative<Obj> {
    let (m, state, exc) = elog_t_instances(monad);
    elog_alternative(m, state, exc)
}

/// `Lake.LogIO.toBaseIO self cfg`: the value unless the action failed or logged at `failLv` or
/// above; the log printed (all of it on failure).
#[lean_obj::lean_export("Lake.LogIO.toBaseIO", erased = [0], world, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn log_io_to_base_io(x: Obj, cfg: &Obj) -> lean_types::Option<Obj> {
    let o = match log_io_to_base_io_with(x, cfg) {
        Some(a) => Obj::new_ctor(1, [a], 0).finish(),
        None => Obj::boxed(0),
    };
    lean_types::Option::from_obj(o)
}

/// `Lake.LogIO.toBaseIO._redArg._lam_0`: `logToStream e out outLv useAnsi` (the replay's step).
#[lean_obj::lean_export("Lake.LogIO.toBaseIO._redArg._lam_0", world, boxed)]
pub fn log_io_to_base_io_lam_0(out: Obj, out_lv: u8, use_ansi: u8, _acc: Obj, e: &Obj) -> Obj {
    log_to_stream(
        e,
        lean_types::init::system::io::Stream::from_obj(out),
        out_lv,
        use_ansi != 0,
    );
    Obj::boxed(0)
}

/// `Lake.LogIO.captureLog` (`ELogT.run?`): `EResult.toProd? <$> self log`.
#[lean_obj::lean_export("Lake.LogIO.captureLog", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn log_io_capture_log(
    functor: lean_types::init::prelude::Functor<Obj>,
    x: Obj,
    log: Obj,
) -> Obj {
    elog_t_run_q(functor, x, log)
}

/// `Lake.LoggerIO.toBaseIO self cfg`: the action run with the configuration's logger.
#[lean_obj::lean_export("Lake.LoggerIO.toBaseIO", erased = [0], world, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn logger_io_to_base_io(x: Obj, cfg: &Obj) -> lean_types::Option<Obj> {
    let c = cfg.ctor().expect("a LogConfig");
    let (out_lv, ansi_mode) = (c.u8(1), c.u8(2));
    let (s, use_ansi) = stream_and_ansi(c.field(0), ansi_mode);
    let logger = logger_io_k_pap(s, boxed_u8(out_lv), boxed_u8(use_ansi)).into_obj();
    let r = lean_obj::closure::decode_est_out(apply(&x, vec![logger, Obj::boxed(0)]));
    // not a Lean exception: `LoggerIO`'s error, a log position (`toBaseIO`).
    lean_types::Option::from_obj(match r {
        Ok(a) => Obj::new_ctor(1, [a], 0).finish(),
        Err(_) => Obj::boxed(0),
    })
}

/// `Lake.LoggerIO.toBaseIO._redArg._lam_0`: `logToStream e out outLv useAnsi`.
#[lean_obj::lean_export("Lake.LoggerIO.toBaseIO._redArg._lam_0", world, boxed)]
pub fn logger_io_to_base_io_lam_0(out: Obj, out_lv: u8, use_ansi: u8, e: &Obj) -> Obj {
    log_to_stream(
        e,
        lean_types::init::system::io::Stream::from_obj(out),
        out_lv,
        use_ansi != 0,
    );
    Obj::boxed(0)
}

/// `Lake.LoggerIO.captureLog self`: the action's value and the entries it logged.
#[lean_obj::lean_export("Lake.LoggerIO.captureLog", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn logger_io_capture_log(x: Obj) -> lean_types::Prod<lean_types::Option<Obj>, Obj> {
    let r: lean_types::init::system::st::Ref<Obj, Obj> =
        lean_types::externs::init::system::st::prim_mk_ref(log_empty());
    let res = lean_obj::closure::decode_est_out(apply(
        &x,
        vec![
            capture_k_pap(r.clone().into_obj()).into_obj(),
            Obj::boxed(0),
        ],
    ));
    // not a Lean exception: `LoggerIO`'s error, a log position.
    let a = match res {
        Ok(a) => Obj::new_ctor(1, [a], 0).finish(),
        Err(_) => Obj::boxed(0),
    };
    let log = lean_types::externs::init::system::st::r_ref_get_(&r);
    lean_types::Prod::from_obj(Obj::new_ctor(0, [a, log], 0).finish())
}

/// `Lake.LoggerIO.captureLog._redArg._lam_0`: `ref.modify (·.push e)`.
#[lean_obj::lean_export("Lake.LoggerIO.captureLog._redArg._lam_0", world, boxed)]
pub fn logger_io_capture_log_lam_0(r: &Obj, e: Obj) -> Obj {
    let r = lean_types::init::system::st::Ref::<Obj, Obj>::cast_ref(r);
    let log = lean_types::externs::init::system::st::r_ref_take(r);
    drop(lean_types::externs::init::system::st::r_ref_put_(
        r,
        log_push(log, e),
    ));
    Obj::boxed(0)
}

/// `Lake.LoggerIO.run?` (`captureLog`).
#[lean_obj::lean_export("Lake.LoggerIO.run?", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn logger_io_run_q(x: Obj) -> lean_types::Prod<lean_types::Option<Obj>, Obj> {
    logger_io_capture_log(x)
}

/// `LoggerIO.toLogIO` of a Rust `LoggerIO` computation `f` (given the logger) on the log `log`:
/// the compiled `EResult` (see [`logger_io_to_log_io`]).
pub(crate) fn to_log_io_with(log: Obj, f: impl FnOnce(&Obj) -> Result<Obj, Obj>) -> Obj {
    let start = Nat::from_u64(LArray::<Obj>::cast_ref(&log).len() as u64).into_obj();
    let r: lean_types::init::system::st::Ref<Obj, Obj> =
        lean_types::externs::init::system::st::prim_mk_ref(log);
    let res = f(&capture_k_pap(r.clone().into_obj()).into_obj());
    let log = lean_types::externs::init::system::st::r_ref_get_(&r);
    match res {
        Ok(a) => Obj::new_ctor(0, [a, log], 0).finish(),
        Err(_) => Obj::new_ctor(1, [start, log], 0).finish(),
    }
}

/// `Lake.LoggerIO.toLogIO self` (v4.37): the action run in `LogIO`, with a logger that appends
/// its entries to the log; a failure fails at the log's position from before the action.
#[lean_obj::lean_export("Lake.LoggerIO.toLogIO", erased = [0], world, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn logger_io_to_log_io(x: Obj, log: Obj) -> Obj {
    to_log_io_with(log, |logger| {
        lean_obj::closure::decode_est_out(apply(&x, vec![logger.clone(), Obj::boxed(0)]))
    })
}

/// `Lake.LoggerIO.run?' self logger`: the action's value with the given logger.
#[lean_obj::lean_export("Lake.LoggerIO.run?'", erased = [0], world, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn logger_io_run_q_prime(x: Obj, logger: Obj) -> lean_types::Option<Obj> {
    let r = lean_obj::closure::decode_est_out(apply(&x, vec![logger, Obj::boxed(0)]));
    // not a Lean exception: `LoggerIO`'s error, a log position (`toBaseIO`).
    lean_types::Option::from_obj(match r {
        Ok(a) => Obj::new_ctor(1, [a], 0).finish(),
        Err(_) => Obj::boxed(0),
    })
}

/// `Lake.Log.any._lam_0`: `f e`.
#[lean_obj::lean_export("Lake.Log.any._lam_0", boxed)]
pub fn log_any_lam_0(f: Obj, e: Obj) -> u8 {
    (apply(&f, vec![e]).unbox() == Some(1)) as u8
}

/// `Lake.Log.filter._lam_0`: `if f e then acc.push e else acc`.
#[lean_obj::lean_export("Lake.Log.filter._lam_0")]
pub fn log_filter_lam_0(f: Obj, acc: Obj, e: Obj) -> Obj {
    if apply(&f, vec![e.clone()]).unbox() == Some(1) {
        LArray::<Obj>::from_obj(acc).push(e).into_obj()
    } else {
        acc
    }
}

// ----- `Log.Pos`'s order and `LogLevel`'s `ToString`

/// `Lake.instDecidableRelPosLt a b`: `a < b` (positions are their indices).
#[lean_obj::lean_export("Lake.instDecidableRelPosLt", boxed)]
pub fn inst_decidable_rel_pos_lt(a: &Obj, b: &Obj) -> bool {
    lean_obj::Nat::cast_ref(a) < lean_obj::Nat::cast_ref(b)
}

/// `Lake.instDecidableRelPosLe a b`: `a ≤ b`.
#[lean_obj::lean_export("Lake.instDecidableRelPosLe", boxed)]
pub fn inst_decidable_rel_pos_le(a: &Obj, b: &Obj) -> bool {
    lean_obj::Nat::cast_ref(a) <= lean_obj::Nat::cast_ref(b)
}

lean_obj::import! {
    pap fn log_level_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_LogLevel_toString___boxed" / 1;
}

/// `Lake.instToStringLogLevel` (private): `⟨LogLevel.toString⟩`.
#[lean_obj::lean_export(
    "_private.Lake.Util.Log.0.Lake.instToStringLogLevel",
    module = "Lake.Util.Log"
)]
pub fn inst_to_string_log_level() -> Obj {
    log_level_to_string_pap().into_obj()
}

/// `Lake.instDecidableEqLogLevel a b` (derived): equal constructors.
#[lean_obj::lean_export("Lake.instDecidableEqLogLevel", boxed)]
pub fn inst_decidable_eq_log_level(a: u8, b: u8) -> bool {
    a == b
}

/// `Lake.instDecidableEqVerbosity a b` (derived): equal constructors.
#[lean_obj::lean_export("Lake.instDecidableEqVerbosity", boxed)]
pub fn inst_decidable_eq_verbosity(a: u8, b: u8) -> bool {
    a == b
}

// ----- `withLoggedIO` (monad-generic)

lean_obj::import! {
    pap fn wlio_mk_ref_pap(erased: Obj, init: Obj) -> lean_obj::closure::Closure = "l_IO_mkRef___boxed" / 3;
    pap fn wlio_set_stdout_pap(stream: Obj) -> lean_obj::closure::Closure = "l_IO_setStdout___boxed" / 2;
    pap fn wlio_set_stderr_pap(stream: Obj) -> lean_obj::closure::Closure = "l_IO_setStderr___boxed" / 2;
    pap fn wlio_lam_0_pap() -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__0___boxed" / 1;
    pap fn wlio_lam_1_pap(buf: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__1___boxed" / 2;
    pap fn wlio_lam_2_pap(pure: Obj, a: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__2" / 3;
    pap fn wlio_lam_3_pap(zero: Obj, log: Obj, bind: Obj, k: Obj, pure: Obj, a: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__3" / 7;
    pap fn wlio_lam_4_pap(pure: Obj, zero: Obj, log: Obj, bind: Obj, lift: Obj, get: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__4" / 7;
    pap fn wlio_lam_5_pap(old_err: Obj, lift: Obj, map_const: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__5" / 4;
    pap fn wlio_lam_6_pap(fin: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__6___boxed" / 2;
    pap fn wlio_lam_7_pap(functor: Obj, lift: Obj, old_out: Obj, bind: Obj, finally: Obj, act: Obj, fst: Obj, k: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__7" / 9;
    pap fn wlio_lam_8_pap(functor: Obj, lift: Obj, bind: Obj, finally: Obj, act: Obj, fst: Obj, k: Obj, stream: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__8" / 9;
    pap fn wlio_lam_9_pap(pure: Obj, zero: Obj, log: Obj, bind: Obj, lift: Obj, functor: Obj, finally: Obj, act: Obj, fst: Obj) -> lean_obj::closure::Closure = "l_Lake_withLoggedIO___redArg___lam__9" / 10;
}

fn wlio_field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn wlio_e() -> Obj {
    Obj::boxed(0)
}

/// `Lake.withLoggedIO x`: `x` with stdout and stderr redirected into a buffer (both restored
/// afterwards, `try … finally`); non-empty output is logged as `stdout/stderr:` information.
#[lean_obj::lean_export("Lake.withLoggedIO", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn with_logged_io(
    monad: lean_types::init::prelude::Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    log: Obj,
    finally: lean_types::init::control::except::MonadFinally<Obj>,
    act: Obj,
) -> Obj {
    let (lift, finally) = (lift.into_obj(), finally.into_obj());
    let m = monad.into_obj();
    let app_inst = wlio_field(&m, 0);
    let bind = wlio_field(&m, 1);
    let functor = wlio_field(&app_inst, 0);
    let pure = wlio_field(&app_inst, 1);
    let empty = Obj::new_ctor(
        0,
        [
            lean_obj::LByteArray::new().into_obj(),
            Nat::from_u64(0).into_obj(),
        ],
        0,
    )
    .finish();
    let mk = apply(
        &lift,
        vec![wlio_e(), wlio_mk_ref_pap(wlio_e(), empty).into_obj()],
    );
    let k = wlio_lam_9_pap(
        pure,
        Obj::boxed(0),
        log,
        bind.clone(),
        lift,
        functor,
        finally,
        act,
        wlio_lam_0_pap().into_obj(),
    );
    apply(&bind, vec![wlio_e(), wlio_e(), mk, k.into_obj()])
}

/// `Lake.withLoggedIO._redArg._lam_0 p`: `p.1`.
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_0", boxed)]
pub fn with_logged_io_lam_0(p: &Obj) -> Obj {
    wlio_field(p, 0)
}

/// `Lake.withLoggedIO._redArg._lam_1 buf`: the buffer's contents (`buf.get`).
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_1", world, boxed)]
pub fn with_logged_io_lam_1(buf: &Obj) -> Obj {
    let r = <lean_types::init::system::st::Ref<Obj, Obj> as Value>::cast_ref(buf);
    lean_types::externs::init::system::st::r_ref_get_(r)
}

/// `Lake.withLoggedIO._redArg._lam_2 pure a _`: `pure a`.
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_2")]
pub fn with_logged_io_lam_2(pure: Obj, a: Obj, _u: Obj) -> Obj {
    apply(&pure, vec![wlio_e(), a])
}

/// `Lake.withLoggedIO._redArg._lam_3 … buf`: the captured output (`String.fromUTF8!`) logged
/// as `stdout/stderr:` information unless empty, then `a` returned.
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_3")]
pub fn with_logged_io_lam_3(
    _zero: Obj,
    log: Obj,
    bind: Obj,
    k: Obj,
    pure: Obj,
    a: Obj,
    buf: Obj,
) -> Obj {
    let data = wlio_field(&buf, 0);
    let bytes = lean_obj::LByteArray::cast_ref(&data).as_slice().to_vec();
    let out = match String::from_utf8(bytes) {
        Ok(s) => s,
        Err(_) => {
            use lean_types::prelude::*;
            // `String.fromUTF8!`: invalid UTF-8 panics, with the empty string as the value.
            let _: Obj = lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(LString::new("").into_obj()),
                LString::new(
                    "PANIC at String.fromUTF8! Init.Data.String.Basic:193:46: invalid UTF-8 string",
                ),
            );
            String::new()
        }
    };
    if out.is_empty() {
        return apply(&pure, vec![wlio_e(), a]);
    }
    let msg = format!("stdout/stderr:\n{}", trim_ascii(&out));
    let entry = Obj::new_ctor(0, [LString::new(&msg).into_obj()], 1)
        .u8(0, 1)
        .finish();
    apply(&bind, vec![wlio_e(), wlio_e(), apply(&log, vec![entry]), k])
}

/// `Lake.withLoggedIO._redArg._lam_4 … a`: the buffer read (`liftM buf.get`), then logged.
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_4")]
pub fn with_logged_io_lam_4(
    pure: Obj,
    zero: Obj,
    log: Obj,
    bind: Obj,
    lift: Obj,
    get: Obj,
    a: Obj,
) -> Obj {
    let k2 = wlio_lam_2_pap(pure.clone(), a.clone()).into_obj();
    let k3 = wlio_lam_3_pap(zero, log, bind.clone(), k2, pure, a).into_obj();
    let read = apply(&lift, vec![wlio_e(), get]);
    apply(&bind, vec![wlio_e(), wlio_e(), read, k3])
}

/// `Lake.withLoggedIO._redArg._lam_5 oldErr lift mapConst _`: `discard <| IO.setStderr oldErr`.
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_5")]
pub fn with_logged_io_lam_5(old_err: Obj, lift: Obj, map_const: Obj, _u: Obj) -> Obj {
    let set = apply(
        &lift,
        vec![wlio_e(), wlio_set_stderr_pap(old_err).into_obj()],
    );
    apply(&map_const, vec![wlio_e(), wlio_e(), Obj::boxed(0), set])
}

/// `Lake.withLoggedIO._redArg._lam_6 fin _`: the finalizer.
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_6", boxed)]
pub fn with_logged_io_lam_6(fin: &Obj, _r: &Obj) -> Obj {
    fin.clone()
}

/// `Lake.withLoggedIO._redArg._lam_7 … oldErr`: `x` run (`try … finally` restoring both
/// streams), its result passed on.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_7")]
pub fn with_logged_io_lam_7(
    functor: Obj,
    lift: Obj,
    old_out: Obj,
    bind: Obj,
    finally: Obj,
    act: Obj,
    fst: Obj,
    k: Obj,
    old_err: Obj,
) -> Obj {
    let map = wlio_field(&functor, 0);
    let map_const = wlio_field(&functor, 1);
    let restore_err = wlio_lam_5_pap(old_err, lift.clone(), map_const.clone()).into_obj();
    let set_out = apply(
        &lift,
        vec![wlio_e(), wlio_set_stdout_pap(old_out).into_obj()],
    );
    let restore_out = apply(&map_const, vec![wlio_e(), wlio_e(), Obj::boxed(0), set_out]);
    let fin = apply(&bind, vec![wlio_e(), wlio_e(), restore_out, restore_err]);
    let r = apply(
        &finally,
        vec![wlio_e(), wlio_e(), act, wlio_lam_6_pap(fin).into_obj()],
    );
    let a = apply(&map, vec![wlio_e(), wlio_e(), fst, r]);
    apply(&bind, vec![wlio_e(), wlio_e(), a, k])
}

/// `Lake.withLoggedIO._redArg._lam_8 … oldOut`: stderr redirected into the buffer.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_8")]
pub fn with_logged_io_lam_8(
    functor: Obj,
    lift: Obj,
    bind: Obj,
    finally: Obj,
    act: Obj,
    fst: Obj,
    k: Obj,
    stream: Obj,
    old_out: Obj,
) -> Obj {
    let k7 = wlio_lam_7_pap(
        functor,
        lift.clone(),
        old_out,
        bind.clone(),
        finally,
        act,
        fst,
        k,
    );
    let set = apply(
        &lift,
        vec![wlio_e(), wlio_set_stderr_pap(stream).into_obj()],
    );
    apply(&bind, vec![wlio_e(), wlio_e(), set, k7.into_obj()])
}

/// `Lake.withLoggedIO._redArg._lam_9 … buf`: stdout redirected into the new buffer.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.withLoggedIO._redArg._lam_9")]
pub fn with_logged_io_lam_9(
    pure: Obj,
    zero: Obj,
    log: Obj,
    bind: Obj,
    lift: Obj,
    functor: Obj,
    finally: Obj,
    act: Obj,
    fst: Obj,
    buf: Obj,
) -> Obj {
    let get = wlio_lam_1_pap(buf.clone()).into_obj();
    let k4 = wlio_lam_4_pap(pure, zero, log, bind.clone(), lift.clone(), get).into_obj();
    let stream = slean_init::system::init::system::io::of_buffer(buf).into_obj();
    let k8 = wlio_lam_8_pap(
        functor,
        lift.clone(),
        bind.clone(),
        finally,
        act,
        fst,
        k4,
        stream.clone(),
    );
    let set = apply(
        &lift,
        vec![wlio_e(), wlio_set_stdout_pap(stream).into_obj()],
    );
    apply(&bind, vec![wlio_e(), wlio_e(), set, k8.into_obj()])
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `Lake.instInhabitedVerbosity`
    #[lean_obj::lean_export("Lake.instInhabitedVerbosity", module = "Lake.Util.Log")]
    pub fn c_l_lake_instinhabitedverbosity() -> u8 {
        1u8
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "log/derived.rs"]
pub mod derived;
