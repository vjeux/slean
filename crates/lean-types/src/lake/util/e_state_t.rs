//! Lean module `Lake.Util.EStateT`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.EResult")]
pub enum EResult<T0, T1, T2> {
    Ok(T2, T1),
    Error(T0, T1),
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EResult<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
}
