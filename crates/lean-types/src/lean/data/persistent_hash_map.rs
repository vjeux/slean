//! Lean module `Lean.Data.PersistentHashMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PersistentHashMap", trivial)]
pub struct PersistentHashMap<T0, T1> {
    root: Node<T0, T1>,
}

#[lean_obj::lean_enum("Lean.PersistentHashMap.Entry")]
pub enum Entry<T0, T1, T2> {
    Entry { key: T0, val: T1 },
    Ref { node: T2 },
    Null,
}

#[lean_obj::lean_enum("Lean.PersistentHashMap.Node")]
pub enum Node<T0, T1> {
    Entries {
        es: lean_obj::LArray<Entry<T0, T1, Node<T0, T1>>>,
    },
    Collision {
        ks: lean_obj::LArray<T0>,
        vs: lean_obj::LArray<T1>,
    },
}

#[lean_obj::lean_struct("Lean.PersistentHashMap.Stats")]
pub struct Stats {
    num_nodes: lean_obj::Nat,
    num_null: lean_obj::Nat,
    num_collisions: lean_obj::Nat,
    max_depth: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PersistentHashMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Entry<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct Node<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Stats;
}
