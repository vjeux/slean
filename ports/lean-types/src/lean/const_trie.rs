//! Lean module `Lean.ConstTrie`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.ConstTrie")]
#[lean(skip(Elim))]
pub enum ConstTrie<T0> {
    Leaf {
        key: crate::init::prelude::Name,
        val: T0,
    },
    Inner {
        key: crate::init::prelude::Name,
        children: lean_obj::LArray<ConstTrie<T0>>,
    },
    Node {
        key: crate::init::prelude::Name,
        val: T0,
        children: lean_obj::LArray<ConstTrie<T0>>,
    },
}

#[lean_obj::lean_struct("Lean.ImportedConsts")]
pub struct ImportedConsts<T0> {
    #[lean("cache?")]
    cache_q: crate::Option<lean_obj::Obj>,
    tree: ImportedTree<T0>,
}

#[lean_obj::lean_enum("Lean.ImportedTree")]
#[lean(skip(Elim))]
pub enum ImportedTree<T0> {
    Mod {
        mod_idx: lean_obj::Nat,
        tree: ConstTrie<T0>,
    },
    Merged {
        key: crate::init::prelude::Name,
        #[lean("entry?")]
        entry_q: crate::Option<crate::Prod<T0, lean_obj::Nat>>,
        children: lean_obj::LArray<ImportedTree<T0>>,
    },
    Lazy {
        key: crate::init::prelude::Name,
        #[lean("entry?")]
        entry_q: crate::Option<crate::Prod<T0, lean_obj::Nat>>,
        children: crate::Thunk<lean_obj::LArray<ImportedTree<T0>>>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ConstTrie<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ImportedConsts<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ImportedTree<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
