//! Lean module `Lean.Log`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.MonadLog")]
pub struct MonadLog<T0> {
    to_monad_file_map: crate::lean::data::position::MonadFileMap<T0>,
    get_ref: T0,
    get_file_name: T0,
    has_errors: T0,
    log_message: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadLog<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
