//! Lean module `Lean.Server.AsyncList`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.AsyncList")]
pub enum AsyncList<T0, T1> {
    Cons {
        hd: T1,
        tl: AsyncList<T0, T1>,
    },
    Delayed {
        tl: crate::lean::server::server_task::ServerTask<
            crate::init::prelude::Except<T0, AsyncList<T0, T1>>,
        >,
    },
    Nil,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AsyncList<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
