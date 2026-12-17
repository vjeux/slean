//! Lean module `Lean.Meta.Sym.Arith.MonadRing`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.MonadCommRing")]
pub struct MonadCommRing<T0> {
    get_comm_ring: T0,
    modify_comm_ring: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.MonadRing")]
pub struct MonadRing<T0> {
    get_ring: T0,
    modify_ring: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadCommRing<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadRing<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
