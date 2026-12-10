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
pub fn log_io_inst_monad_lift_io() -> Obj {
    log_io_lift_io_pap().into_obj()
}

/// `Lake.LoggerIO.instMonadError`: `⟨MonadLog.error⟩`.
pub fn logger_io_inst_monad_error() -> Obj {
    logger_io_error_pap().into_obj()
}

/// `Lake.LoggerIO.instMonadLiftIO`: `⟨MonadError.runIO⟩`.
pub fn logger_io_inst_monad_lift_io() -> Obj {
    logger_io_lift_io_pap().into_obj()
}

/// `Lake.LoggerIO.instMonadLiftLogIO`: `⟨ELogT.replayLog⟩`, over `LoggerIO`'s monad
/// (`ReaderT _ (EIO Unit)`) and its logger's lifted `logEntry`.
pub fn logger_io_inst_monad_lift_log_io() -> Obj {
    let m = lean_calls::init::prelude::reader_t_inst_monad(
        lean_calls::init::system::io::inst_monad_eio(),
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
pub fn log_inst_append() -> Obj {
    log_append_pap().into_obj()
}

/// `Lake.Log.instEmptyCollection`: `⟨Log.empty⟩`.
pub fn log_inst_empty_collection() -> Obj {
    log_empty()
}

/// `Lake.Log.instToString`: `⟨Log.toString⟩`.
pub fn log_inst_to_string() -> Obj {
    log_to_string_pap().into_obj()
}

/// `Lake.instCoeHandleOutStream`: `⟨fun h => .stream (.ofHandle h)⟩`.
pub fn inst_coe_handle_out_stream() -> Obj {
    coe_handle_pap().into_obj()
}

/// `Lake.instCoeStreamOutStream`: `⟨.stream⟩`.
pub fn inst_coe_stream_out_stream() -> Obj {
    coe_stream_pap().into_obj()
}

/// `Lake.instFromJsonLogEntry` (derived).
pub fn inst_from_json_log_entry() -> Obj {
    from_json_log_entry_pap().into_obj()
}

/// `Lake.instFromJsonLog`: `⟨(Log.mk <$> fromJson? ·)⟩`, over the entries' instance.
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
pub fn inst_to_json_log() -> Obj {
    to_json_log_pap(to_json_log_entry_pap().into_obj()).into_obj()
}

/// `Lake.instToJsonLogLevel` (derived).
pub fn inst_to_json_log_level() -> Obj {
    to_json_log_level_pap().into_obj()
}

/// `Lake.instToStringLogEntry`: `⟨LogEntry.toString⟩` (no ANSI).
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
pub fn inst_ord_pos() -> Obj {
    ord_pos_pap().into_obj()
}

/// `Lake.instMaxLogLevel`: `maxOfLe`.
pub fn inst_max_log_level() -> Obj {
    max_log_level_pap().into_obj()
}

/// `Lake.instMaxVerbosity`: `maxOfLe`.
pub fn inst_max_verbosity() -> Obj {
    max_verbosity_pap().into_obj()
}

/// `Lake.instMinLogLevel`: `minOfLe`.
pub fn inst_min_log_level() -> Obj {
    min_log_level_pap().into_obj()
}

/// `Lake.instMinVerbosity`: `minOfLe`.
pub fn inst_min_verbosity() -> Obj {
    min_verbosity_pap().into_obj()
}

/// `Lake.instMaxPos`: `maxOfLe`.
pub fn inst_max_pos() -> Obj {
    max_pos_pap().into_obj()
}

/// `Lake.instMinPos`: `minOfLe`.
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
pub fn inst_pos_zero() -> Obj {
    Nat::from_u64(0).into_obj()
}

/// `Lake.instLELogLevel` and the other `LE`/`LT` instances of the module: a structure of a
/// proof (nothing at run time).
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
pub fn inst_max_log_level_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { a } else { b }
}

/// `Lake.instMinLogLevel._lam_0`: `minOfLe` (`b` if `a > b`).
pub fn inst_min_log_level_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { b } else { a }
}

/// `Lake.instMaxVerbosity._lam_0`: `maxOfLe`.
pub fn inst_max_verbosity_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { a } else { b }
}

/// `Lake.instMinVerbosity._lam_0`: `minOfLe`.
pub fn inst_min_verbosity_lam_0(a: u8, b: u8) -> u8 {
    if enum_cmp(a, b) == 2 { b } else { a }
}

/// `Lake.instMaxPos._lam_0`: `maxOfLe` over `·.val ≤ ·.val` (`b` if `a ≤ b`).
pub fn inst_max_pos_lam_0(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        b.clone()
    } else {
        a.clone()
    }
}

/// `Lake.instMinPos._lam_0`: `minOfLe` over `·.val ≤ ·.val` (`a` if `a ≤ b`).
pub fn inst_min_pos_lam_0(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lake.instOrdPos._lam_0`: `compare ·.val ·.val`.
pub fn inst_ord_pos_lam_0(a: &Obj, b: &Obj) -> u8 {
    match Nat::cast_ref(a).cmp(Nat::cast_ref(b)) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `Lake.instToStringLogEntry._lam_0`: `LogEntry.toString` with no ANSI.
pub fn inst_to_string_log_entry_lam_0(e: &Obj) -> Obj {
    entry_to_string(e, false).into_obj()
}

/// `Lake.instCoeHandleOutStream._lam_0`: `.stream (.ofHandle h)`.
pub fn inst_coe_handle_out_stream_lam_0(h: Obj) -> Obj {
    Obj::new_ctor(
        2,
        [lean_calls::init::system::io::of_handle(h).into_obj()],
        0,
    )
    .finish()
}

/// `Lake.instCoeStreamOutStream._lam_0`: `.stream`.
pub fn inst_coe_stream_out_stream_lam_0(s: Obj) -> Obj {
    Obj::new_ctor(2, [s], 0).finish()
}

/// `Lake.instFromJsonLog._lam_0`: `Log.mk <$> fromJson? j` (the entries' instance first).
pub fn inst_from_json_log_lam_0(inst: Obj, j: Obj) -> Obj {
    lean_calls::lean::data::json::from_to_json::basic::array_from_json_q::<Obj>(
        lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(inst),
        lean_types::lean::data::json::basic::Json::from_obj(j),
    )
    .into_obj()
}

/// `Lake.instToJsonLog._lam_0`: `toJson log.entries` (the entries' instance first).
pub fn inst_to_json_log_lam_0(inst: Obj, log: Obj) -> Obj {
    lean_calls::lean::data::json::from_to_json::basic::array_to_json::<Obj>(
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
    lean_calls::init::system::io_error::to_string(
        lean_types::init::system::io_error::Error::from_obj(e.clone()),
    )
    .into_obj()
}

/// `Lake.LogIO.instMonadLiftIO._lam_0` (`MonadError.runIO` at `LogIO`): the action's value, or
/// its error logged as an error entry and the log position of it thrown.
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
pub fn logger_io_inst_monad_error_lam_0(msg: Obj, logger: &Obj) -> Obj {
    drop(apply(logger, vec![error_entry(msg), Obj::boxed(0)]));
    est_error_unit()
}

/// `Lake.LoggerIO.instMonadLiftIO._lam_0` (`MonadError.runIO` at `LoggerIO`): the action's
/// value, or its error logged as an error entry and `throw ()`.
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
pub fn logger_io_inst_monad_lift_log_io_lam_0(_unit: Obj, e: Obj, logger: &Obj) -> Obj {
    let r = apply(logger, vec![e, Obj::boxed(0)]);
    Obj::new_ctor(0, [r], 0).finish()
}

/// `Lake.LoggerIO.instMonadLiftLogIO._lam_2` (`ELogT.replayLog` at `LogIO`, `LoggerIO`): the
/// action run on the empty log, its entries replayed to the logger, then its value, or
/// `failure` (`throw ()`) on an error.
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
pub fn log_verbose(
    _monad: &lean_types::init::prelude::Monad<Obj>,
    logger: Obj,
    message: LString,
) -> Obj {
    apply(&logger, vec![entry(0, message)])
}

/// `Lake.logInfo message`: `logEntry (.info message)`.
pub fn log_info(
    _monad: &lean_types::init::prelude::Monad<Obj>,
    logger: Obj,
    message: LString,
) -> Obj {
    apply(&logger, vec![entry(1, message)])
}

/// `Lake.logWarning message`: `logEntry (.warning message)`.
pub fn log_warning(logger: Obj, message: LString) -> Obj {
    apply(&logger, vec![entry(2, message)])
}

/// `Lake.logError message`: `logEntry (.error message)`.
pub fn log_error(logger: Obj, message: LString) -> Obj {
    apply(&logger, vec![entry(3, message)])
}

/// `Lake.logSerialMessage msg`: `logEntry (.ofSerialMessage msg)` unless the message is silent.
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
pub fn log_message_lam_0(logger: Obj, e: Obj) -> Obj {
    apply(&logger, vec![e])
}

/// `Lake.MonadLog.nop`: `logEntry _ := pure ()`.
pub fn monad_log_nop(pure: lean_types::init::prelude::Pure<Obj>) -> Obj {
    nop_k_pap(pure.into_obj()).into_obj()
}

/// `Lake.MonadLog.nop._redArg._lam_0`.
pub fn monad_log_nop_lam_0(pure: Obj, _e: &Obj) -> Obj {
    apply(&pure, vec![Obj::boxed(0), Obj::boxed(0)])
}

/// `Lake.MonadLog.lift self`: `logEntry e := liftM (self.logEntry e)`.
pub fn monad_log_lift(lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>, this: Obj) -> Obj {
    lift_k_pap(this, lift.into_obj()).into_obj()
}

/// `Lake.MonadLog.lift._redArg._lam_0`.
pub fn monad_log_lift_lam_0(this: Obj, lift: Obj, e: Obj) -> Obj {
    let x = apply(&this, vec![e]);
    apply(&lift, vec![Obj::boxed(0), x])
}

/// `Lake.pushLogEntry e`: `modify (·.push e)`.
pub fn push_log_entry(state: lean_types::init::prelude::MonadStateOf<Obj>, e: Obj) -> Obj {
    modify_get(state.as_obj(), push_k_pap(e))
}

/// `Lake.pushLogEntry._redArg._lam_0`: `fun log => ((), log.push e)`.
pub fn push_log_entry_lam_0(e: Obj, log: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), log_push(log, e)], 0).finish()
}

/// `Lake.MonadLog.ofMonadState`: `⟨pushLogEntry⟩`.
pub fn monad_log_of_monad_state(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    push_log_entry_pap(Obj::boxed(0), state.into_obj()).into_obj()
}

/// `Lake.getLog`: `get`.
pub fn get_log(state: &lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    inst_field(state.as_obj(), 0)
}

/// `Lake.getLogPos`: `(·.endPos) <$> getLog`.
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
pub fn get_log_pos_lam_0(log: &Obj) -> Obj {
    log_end_pos(log)
}

/// `Lake.takeLog`: `modifyGet fun log => (log, {})`.
pub fn take_log(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    modify_get(state.as_obj(), take_log_k_pap())
}

/// `Lake.takeLog._redArg._lam_0`.
pub fn take_log_lam_0(log: Obj) -> Obj {
    Obj::new_ctor(0, [log, log_empty()], 0).finish()
}

/// `Lake.takeLogFrom pos`: `modifyGet fun log => (log.takeFrom pos, log.dropFrom pos)`.
pub fn take_log_from(state: lean_types::init::prelude::MonadStateOf<Obj>, pos: Obj) -> Obj {
    modify_get(state.as_obj(), take_log_from_k_pap(pos))
}

/// `Lake.takeLogFrom._redArg._lam_0`.
pub fn take_log_from_lam_0(pos: Obj, log: Obj) -> Obj {
    let taken = log_take_from(&log, pos.clone());
    Obj::new_ctor(0, [taken, log_drop_from(log, &pos)], 0).finish()
}

/// `Lake.dropLogFrom pos`: `modify (·.dropFrom pos)`.
pub fn drop_log_from(state: lean_types::init::prelude::MonadStateOf<Obj>, pos: Obj) -> Obj {
    modify_get(state.as_obj(), drop_log_from_k_pap(pos))
}

/// `Lake.dropLogFrom._redArg._lam_0`.
pub fn drop_log_from_lam_0(pos: &Obj, log: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), log_drop_from(log, pos)], 0).finish()
}
