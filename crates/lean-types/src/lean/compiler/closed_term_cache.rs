//! Lean module `Lean.Compiler.ClosedTermCache`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ClosedTermCache")]
#[derive(LeanInhabited)]
#[lean(default = <ClosedTermCache as ClosedTermCacheApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf()))), <crate::List<crate::lean::expr::Expr> as crate::ListApi<_>>::nil()))]
pub struct ClosedTermCache {
    map: lean_obj::Obj,
    const_names: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    rev_exprs: crate::List<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ClosedTermCache;
}
