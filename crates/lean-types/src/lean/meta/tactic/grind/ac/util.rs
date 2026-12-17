//! Lean module `Lean.Meta.Tactic.Grind.AC.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.ACM.Context", trivial)]
pub struct Context {
    op_id: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.MonadGetStruct", trivial)]
pub struct MonadGetStruct<T0> {
    get_struct: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct MonadGetStruct<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
