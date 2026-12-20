//! Lean module `Lean.Fmt.Util.RangeTree`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.RangeTree", trivial)]
#[derive(LeanRepr)]
pub struct RangeTree<T0> {
    roots: lean_obj::LArray<RangeTreeNode<T0>>,
}

#[lean_obj::lean_struct("Lean.Fmt.RangeTreeNode")]
#[derive(LeanRepr)]
pub struct RangeTreeNode<T0> {
    range: crate::lean::syntax::Range,
    value: T0,
    children: lean_obj::LArray<RangeTreeNode<T0>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RangeTree<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RangeTreeNode<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
