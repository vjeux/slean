//! Lean module `Lean.Meta.Tactic.Grind.PropagatorAttr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.BuiltinPropagators")]
#[derive(LeanInhabited)]
#[lean(default = <BuiltinPropagators as BuiltinPropagatorsApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, crate::List<lean_obj::Obj>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, crate::List<lean_obj::Obj>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, crate::List<lean_obj::Obj>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, crate::List<lean_obj::Obj>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16]))))))]
pub struct BuiltinPropagators {
    up: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::List<lean_obj::Obj>,
    >,
    down: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::List<lean_obj::Obj>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BuiltinPropagators;
}
