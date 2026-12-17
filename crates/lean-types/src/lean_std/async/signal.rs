//! Lean module `Std.Async.Signal`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Async.Signal")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(BEq), skip(Repr), skip(Elim))]
pub enum Signal {
    Sighup,
    Sigint,
    Sigquit,
    Sigtrap,
    Sigabrt,
    Sigusr1,
    Sigusr2,
    Sigalrm,
    Sigterm,
    Sigchld,
    Sigcont,
    Sigtstp,
    Sigttin,
    Sigttou,
    Sigurg,
    Sigxcpu,
    Sigxfsz,
    Sigvtalrm,
    Sigprof,
    Sigwinch,
    Sigio,
    Sigsys,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
