//! Lean module `Lean.Data.RBMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.RBColor")]
pub enum RBColor {
    Red,
    Black,
}

#[lean_obj::lean_enum("Lean.RBNode")]
pub enum RBNode<T0, T1> {
    Leaf,
    Node {
        #[lean(scalar = u8)]
        color: RBColor,
        lchild: RBNode<T0, T1>,
        key: T0,
        val: T1,
        rchild: RBNode<T0, T1>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RBNode<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
