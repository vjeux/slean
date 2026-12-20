//! Lean module `Std.Internal.Sat.AIG.If`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.RefVec.IfInput")]
pub struct IfInput<T0> {
    discr: crate::lean_std::internal::sat::aig::basic::Ref<T0>,
    lhs: crate::lean_std::internal::sat::aig::basic::RefVec<T0>,
    rhs: crate::lean_std::internal::sat::aig::basic::RefVec<T0>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct IfInput<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
