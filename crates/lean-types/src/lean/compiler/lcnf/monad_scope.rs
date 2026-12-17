//! Lean module `Lean.Compiler.LCNF.MonadScope`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.MonadScope")]
pub struct MonadScope<T0> {
    get_scope: T0,
    with_scope: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadScope<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
