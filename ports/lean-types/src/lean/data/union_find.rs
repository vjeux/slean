//! Lean module `Lean.Data.UnionFind`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Data.UnionFind.0.Lean.UnionFind.Node")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Node as NodeApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct Node {
    parent: lean_obj::Nat,
    rank: lean_obj::Nat,
    next: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Node;
}
