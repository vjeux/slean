//! Lean module `Std.Sync.CancellationToken`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.CancellationReason")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(Elim))]
pub enum CancellationReason {
    Deadline,
    Shutdown,
    Cancel,
    Custom { msg: lean_obj::LString },
}

#[lean_obj::lean_struct(
    "Std.CancellationToken",
    ctor = "_private.Std.Sync.CancellationToken.0.Std.CancellationToken.mk",
    trivial
)]
pub struct CancellationToken {
    state: crate::lean_std::sync::mutex::Mutex<State>,
}

#[lean_obj::lean_enum("_private.Std.Sync.CancellationToken.0.Std.CancellationToken.Consumer")]
#[lean(skip(Elim))]
pub enum Consumer {
    Normal {
        promise: crate::init::system::promise::Promise<lean_obj::Obj>,
    },
    Select {
        finished: crate::lean_std::r#async::select::Waiter<lean_obj::Obj>,
    },
}

#[lean_obj::lean_struct("_private.Std.Sync.CancellationToken.0.Std.CancellationToken.State")]
pub struct State {
    reason: crate::Option<CancellationReason>,
    consumers: crate::init::data::queue::Queue<Consumer>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CancellationReason;
    pub struct CancellationToken;
    pub struct Consumer;
    pub struct State;
}
