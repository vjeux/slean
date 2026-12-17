//! Lean module `Lean.Data.PersistentArray`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PersistentArray")]
pub struct PersistentArray<T0> {
    root: PersistentArrayNode<T0>,
    tail: lean_obj::LArray<T0>,
    size: lean_obj::Nat,
    shift: usize,
    tail_off: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.PersistentArray.Stats")]
pub struct Stats {
    num_nodes: lean_obj::Nat,
    depth: lean_obj::Nat,
    tail_size: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.PersistentArrayNode")]
pub enum PersistentArrayNode<T0> {
    Node {
        cs: lean_obj::LArray<PersistentArrayNode<T0>>,
    },
    Leaf {
        vs: lean_obj::LArray<T0>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PersistentArray<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Stats;
    pub struct PersistentArrayNode<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
