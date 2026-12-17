//! Lean module `Lean.Meta.Sym.AlphaShareBuilder`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.Internal.MonadShareCommon")]
pub struct MonadShareCommon<T0> {
    share1: lean_obj::Obj,
    assert_shared: lean_obj::Obj,
    is_debug_enabled: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadShareCommon<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
