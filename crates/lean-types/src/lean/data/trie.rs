//! Lean module `Lean.Data.Trie`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Data.Trie")]
pub enum Trie<T0> {
    Leaf(crate::Option<T0>),
    Node1(crate::Option<T0>, u8, Trie<T0>),
    Node(
        crate::Option<T0>,
        crate::ByteArray,
        lean_obj::LArray<Trie<T0>>,
    ),
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Trie<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
