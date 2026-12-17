//! Lean module `Lean.Data.PrefixTree`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PrefixTreeNode", ctor = "Lean.PrefixTreeNode.Node")]
pub struct PrefixTreeNode<T0, T1> {
    #[lean("a._@._internal._hyg.0")]
    a0: crate::Option<T1>,
    #[lean("a._@._internal._hyg.0")]
    a1: crate::lean_std::data::tree_map::raw::basic::Raw<T0, PrefixTreeNode<T0, T1>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PrefixTreeNode<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
