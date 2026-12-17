//! Lean module `Lean.Meta.Match.MatchEqsExt`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Match.MatchEqns")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <MatchEqns as MatchEqnsApi>::mk(<lean_obj::LArray<crate::init::prelude::Name>>::new(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::meta::r#match::matcher_info::MatcherInfo as crate::derive::Inhabited>::default_value()))]
pub struct MatchEqns {
    eqn_names: lean_obj::LArray<crate::init::prelude::Name>,
    splitter_name: crate::init::prelude::Name,
    splitter_match_info: crate::lean::meta::r#match::matcher_info::MatcherInfo,
}

#[lean_obj::lean_struct("Lean.Meta.Match.MatchEqnsExtState")]
#[derive(LeanInhabited)]
#[lean(default = <MatchEqnsExtState as MatchEqnsExtStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct MatchEqnsExtState {
    map: lean_obj::Obj,
    eqns: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MatchEqns;
    pub struct MatchEqnsExtState;
}
