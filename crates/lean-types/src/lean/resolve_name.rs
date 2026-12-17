//! Lean module `Lean.ResolveName`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.MonadResolveName")]
pub struct MonadResolveName<T0> {
    get_curr_namespace: T0,
    get_open_decls: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadResolveName<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
