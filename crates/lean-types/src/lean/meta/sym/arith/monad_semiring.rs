//! Lean module `Lean.Meta.Sym.Arith.MonadSemiring`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.MonadCommSemiring")]
pub struct MonadCommSemiring<T0> {
    get_comm_semiring: T0,
    modify_comm_semiring: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.MonadSemiring")]
pub struct MonadSemiring<T0> {
    get_semiring: T0,
    modify_semiring: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadCommSemiring<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadSemiring<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
