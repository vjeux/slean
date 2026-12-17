//! Lean module `Lean.Meta.Sym.Arith.MonadVar`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.MonadGetVar", trivial)]
pub struct MonadGetVar<T0> {
    get_var: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.MonadMkVar", trivial)]
pub struct MonadMkVar<T0> {
    mk_var: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadGetVar<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadMkVar<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
