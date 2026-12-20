//! Lake's `ELogT` monad (`Lake.Util.Log`) for ports of `LogIO` functions. `LogIO α` is
//! `EStateT Log.Pos Log BaseIO α`: compiled, a function of the log (`Log` is its entries' array)
//! returning `EResult Log.Pos Log α`, constructor 0 `ok a log` or 1 `error pos log`, where an
//! error's position is the log position it fails at (`Log.Pos` is its `Nat`).

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::system::io_error::Error as IoError;

/// LogLevel: 0 `trace` (Lake's `logVerbose`), 1 `info`, 2 `warning`, 3 `error`.
pub(crate) const TRACE: u8 = 0;
pub(crate) const INFO: u8 = 1;
pub(crate) const WARNING: u8 = 2;
pub(crate) const ERROR: u8 = 3;

/// The log of a running `LogIO` port.
pub(crate) struct Log(Option<LArray<Obj>>);

/// A failed `LogIO` computation: the log position to throw.
pub(crate) struct Failed(pub usize);

impl Log {
    pub(crate) fn of(log: Obj) -> Self {
        Log(Some(LArray::from_obj(log)))
    }

    fn entries(&self) -> &LArray<Obj> {
        self.0.as_ref().expect("the log is present")
    }

    /// `getLogPos`: the number of entries.
    pub(crate) fn pos(&self) -> usize {
        self.entries().len()
    }

    /// The entries so far (a shared copy).
    pub(crate) fn snapshot(&self) -> Obj {
        self.entries().clone().into_obj()
    }

    /// The entries, leaving the log empty until it is replaced.
    pub(crate) fn take(&mut self) -> Obj {
        self.0.take().expect("the log is present").into_obj()
    }

    /// `logEntry e` of an entry object.
    pub(crate) fn push_entry(&mut self, e: Obj) {
        let entries = self.0.take().expect("the log is present");
        self.0 = Some(entries.push(e));
    }

    /// `logEntry {level, message}`.
    pub(crate) fn push(&mut self, level: u8, message: &str) {
        let entry = Obj::new_ctor(0, [LString::new(message).into_obj()], 1)
            .u8(0, level)
            .finish();
        let entries = self.0.take().expect("the log is present");
        self.0 = Some(entries.push(entry));
    }

    /// Whether an entry from `pos` on is an error (`(log.takeFrom pos).any (·.level matches .error)`).
    pub(crate) fn has_error_from(&self, pos: usize) -> bool {
        self.entries()
            .iter()
            .skip(pos)
            .any(|e| e.ctor().is_some_and(|c| c.u8(0) == ERROR))
    }

    /// Whether an entry from `pos` on is above trace level (an info, a warning or an error).
    pub(crate) fn above_trace_from(&self, pos: usize) -> bool {
        self.entries()
            .iter()
            .skip(pos)
            .any(|e| e.ctor().is_some_and(|c| c.u8(0) > TRACE))
    }

    /// `ELog.error msg`: log the error, fail at the position before it.
    pub(crate) fn error(&mut self, message: &str) -> Failed {
        let pos = self.pos();
        self.push(ERROR, message);
        Failed(pos)
    }

    /// An `IO` action lifted into `LogIO` (`MonadError.runIO`): its error becomes a logged error.
    pub(crate) fn io<T>(&mut self, r: Result<T, IoError>) -> Result<T, Failed> {
        r.map_err(|e| {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            self.error(msg.as_str())
        })
    }

    /// The compiled result: `EResult.ok a log` or `EResult.error pos log`.
    pub(crate) fn finish(mut self, r: Result<Obj, Failed>) -> Obj {
        let log = self.0.take().expect("the log is present").into_obj();
        match r {
            Ok(a) => Obj::new_ctor(0, [a, log], 0).finish(),
            Err(Failed(pos)) => {
                let pos = Nat::from_u64(pos as u64).into_obj();
                Obj::new_ctor(1, [pos, log], 0).finish()
            }
        }
    }
}

/// `withLogErrorPos x`: a failure of `x` fails at the log position before `x`.
pub(crate) fn with_log_error_pos<T>(
    log: &mut Log,
    x: impl FnOnce(&mut Log) -> Result<T, Failed>,
) -> Result<T, Failed> {
    let ini = log.pos();
    x(log).map_err(|_| Failed(ini))
}

/// `errorWithLog x`: log with `x`, then fail at the position before it.
pub(crate) fn error_with_log<T>(log: &mut Log, x: impl FnOnce(&mut Log)) -> Result<T, Failed> {
    let ini = log.pos();
    x(log);
    Err(Failed(ini))
}

/// `s.trimAscii` (`Char.isWhitespace`: space, tab, CR, LF).
pub(crate) fn trim_ascii(s: &str) -> &str {
    s.trim_matches([' ', '\t', '\r', '\n'])
}
