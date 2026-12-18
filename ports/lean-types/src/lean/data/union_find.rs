//! Lean module `Lean.Data.UnionFind`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("_private.Lean.Data.UnionFind.0.Lean.UnionFind.Node")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Node as NodeApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct Node {
    parent: lean_obj::Nat,
    rank: lean_obj::Nat,
    next: lean_obj::Nat,
}

/// `UnionFind`: its array of nodes (a structure of one field, so its value is the array).
#[lean_obj::lean_struct("Lean.UnionFind", trivial)]
pub struct UnionFind {
    arr: lean_obj::LArray<Node>,
}

/// `UnionFind.UnionFindIter` (new in v4.37): the iterator over a class's members.
#[lean_obj::lean_struct("Lean.UnionFind.UnionFindIter")]
pub struct UnionFindIter {
    uf: UnionFind,
    start: lean_obj::Nat,
    current: lean_obj::Nat,
    first: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Node;
    pub struct UnionFind;
    pub struct UnionFindIter;
}
