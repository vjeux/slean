//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull.0.Lean.Meta.Grind.Arith.Cutsat.Bounds"
)]
#[derive(LeanInhabited)]
#[lean(default =<Bounds as BoundsApi>:: mk (< crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::Int, HullEntry> as crate::lean_std::data::tree_map::basic::TreeMapApi<lean_obj::Int, HullEntry>>:: mk (< crate::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Int, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<lean_obj::Int, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Int, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Int, lean_obj::Obj>>:: leaf ())), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32])))))]
pub struct Bounds {
    ordered: crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::Int, HullEntry>,
    index: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull.0.Lean.Meta.Grind.Arith.Cutsat.HullEntry"
)]
pub struct HullEntry {
    lin: crate::init::data::int::linear::Poly,
    k: lean_obj::Int,
    atom: crate::lean::meta::tactic::grind::arith::cutsat::types::OrHullAtom,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Bounds;
    pub struct HullEntry;
}
