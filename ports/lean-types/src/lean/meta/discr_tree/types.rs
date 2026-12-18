//! Lean module `Lean.Meta.DiscrTree.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.DiscrTree", trivial)]
pub struct DiscrTree<T0> {
    root: crate::lean::data::persistent_hash_map::PersistentHashMap<Key, Trie<T0>>,
}

#[lean_obj::lean_enum("Lean.Meta.DiscrTree.Key")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <Key as KeyApi>::star())]
pub enum Key {
    Star,
    Other,
    Lit(crate::lean::expr::Literal),
    Fvar(crate::lean::expr::FVarId, lean_obj::Nat),
    Const(crate::init::prelude::Name, lean_obj::Nat),
    Arrow,
    Proj(crate::init::prelude::Name, lean_obj::Nat, lean_obj::Nat),
}

#[lean_obj::lean_enum("Lean.Meta.DiscrTree.Trie")]
#[lean(skip(Elim))]
pub enum Trie<T0> {
    Chain {
        key: Key,
        child: Trie<T0>,
    },
    Node {
        vs: lean_obj::LArray<T0>,
        children: lean_obj::LArray<crate::Prod<Key, Trie<T0>>>,
    },
    Lazy {
        t: crate::Thunk<Trie<T0>>,
    },
    Suffix {
        keys: lean_obj::LArray<Key>,
        i: lean_obj::Nat,
        v: T0,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DiscrTree<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Key;
    pub struct Trie<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
