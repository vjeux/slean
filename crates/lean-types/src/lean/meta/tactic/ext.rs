//! Lean module `Lean.Meta.Tactic.Ext`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Ext.ExtTheorem")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = <ExtTheorem as ExtTheoremApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), <lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>::new()))]
pub struct ExtTheorem {
    decl_name: crate::init::prelude::Name,
    priority: lean_obj::Nat,
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
}

#[lean_obj::lean_struct("Lean.Meta.Ext.ExtTheorems")]
#[derive(LeanInhabited)]
#[lean(default = <ExtTheorems as ExtTheoremsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<ExtTheorem> as crate::lean::meta::discr_tree::types::DiscrTreeApi<ExtTheorem>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<ExtTheorem>>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct ExtTheorems {
    tree: crate::lean::meta::discr_tree::types::DiscrTree<ExtTheorem>,
    erased: lean_obj::Obj,
}

/// `Hash`/`Eq` of [`ExtTheorem`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::ExtTheorem {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<ExtTheorem as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <ExtTheorem as lean_obj::Value>::cast_ref(a),
            <ExtTheorem as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExtTheorem;
    pub struct ExtTheorems;
}
