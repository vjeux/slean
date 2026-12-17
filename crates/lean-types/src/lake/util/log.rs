//! Lean module `Lake.Util.Log`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.AnsiMode")]
#[derive(LeanRepr)]
pub enum AnsiMode {
    Auto,
    Ansi,
    NoAnsi,
}

#[lean_obj::lean_struct("Lake.Log", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <Log as LogApi>::mk(<lean_obj::LArray<LogEntry>>::new()))]
pub struct Log {
    entries: lean_obj::LArray<LogEntry>,
}

#[lean_obj::lean_struct("Lake.Log.Pos", trivial)]
#[derive(LeanInhabited, LeanDecidableEq)]
#[lean(default = <Pos as PosApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct Pos {
    val: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lake.LogEntry")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(borrowed(ToJson))]
#[lean(default = <LogEntry as LogEntryApi>::mk(<LogLevel as crate::derive::Inhabited>::default_value(), lean_obj::LString::new("")))]
pub struct LogEntry {
    #[lean(scalar = u8)]
    level: LogLevel,
    message: lean_obj::LString,
}

#[lean_obj::lean_enum("Lake.LogLevel")]
#[derive(LeanToJson, LeanFromJson, LeanRepr, LeanInhabited, LeanOrd)]
#[lean(default = crate::lake::util::log::LogLevel::Trace)]
pub enum LogLevel {
    Trace,
    Info,
    Warning,
    Error,
}

#[lean_obj::lean_enum("Lake.Verbosity")]
#[derive(LeanRepr, LeanOrd)]
pub enum Verbosity {
    Quiet,
    Normal,
    Verbose,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Log;
    pub struct Pos;
    pub struct LogEntry;
}
