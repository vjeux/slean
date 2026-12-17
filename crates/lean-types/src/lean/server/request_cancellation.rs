//! Lean module `Lean.Server.RequestCancellation`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.MonadCancellable", trivial)]
pub struct MonadCancellable<T0> {
    check_cancelled: T0,
}

#[lean_obj::lean_enum("Lean.Server.RequestCancellation", inductive)]
pub enum RequestCancellation {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Lean.Server.RequestCancellationToken")]
pub struct RequestCancellationToken {
    cancelled_by_cancel_request: crate::init::system::cancel_token::CancelToken,
    cancelled_by_edit: crate::init::system::cancel_token::CancelToken,
    request_cancellation_promise: crate::init::system::promise::Promise<lean_obj::Obj>,
    edit_cancellation_promise: crate::init::system::promise::Promise<lean_obj::Obj>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadCancellable<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RequestCancellation;
    pub struct RequestCancellationToken;
}
