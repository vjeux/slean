//! Lean module `Std.Sync.Mutex`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Mutex", ctor = "_private.Std.Sync.Mutex.0.Std.Mutex.mk")]
pub struct Mutex<T0> {
    r#ref: lean_obj::Obj,
    mutex: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Mutex<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
