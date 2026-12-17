//! Lean module `Lean.Server.ServerTask`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.ServerTask", trivial)]
pub struct ServerTask<T0> {
    task: crate::Task<T0>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ServerTask<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
