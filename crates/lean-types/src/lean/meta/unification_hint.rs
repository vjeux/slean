//! Lean module `Lean.Meta.UnificationHint`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.UnificationConstraint")]
pub struct UnificationConstraint {
    lhs: crate::lean::expr::Expr,
    rhs: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.UnificationHint")]
pub struct UnificationHint {
    pattern: UnificationConstraint,
    constraints: crate::List<UnificationConstraint>,
}

#[lean_obj::lean_struct("Lean.Meta.UnificationHintEntry")]
#[derive(LeanInhabited)]
#[lean(default = <UnificationHintEntry as UnificationHintEntryApi>::mk(<lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>::new(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct UnificationHintEntry {
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    val: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Meta.UnificationHints", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <UnificationHints as UnificationHintsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<crate::init::prelude::Name> as crate::lean::meta::discr_tree::types::DiscrTreeApi<crate::init::prelude::Name>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::init::prelude::Name>>>>::null(); 32]))))))]
pub struct UnificationHints {
    discr_tree: crate::lean::meta::discr_tree::types::DiscrTree<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct UnificationConstraint;
    pub struct UnificationHint;
    pub struct UnificationHintEntry;
    pub struct UnificationHints;
}
