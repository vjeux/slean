//! Lean module `Lean.Meta.Tactic.Simp.Simproc`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Simp.BuiltinSimprocs")]
#[derive(LeanInhabited)]
#[lean(default = <BuiltinSimprocs as BuiltinSimprocsApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, crate::init::core::Sum<lean_obj::Obj, lean_obj::Obj>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, crate::init::core::Sum<lean_obj::Obj, lean_obj::Obj>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16]))))))]
pub struct BuiltinSimprocs {
    keys: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    >,
    procs: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::init::core::Sum<lean_obj::Obj, lean_obj::Obj>,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.SimprocDecl")]
#[derive(LeanInhabited)]
#[lean(default = <SimprocDecl as SimprocDeclApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>::new()))]
pub struct SimprocDecl {
    decl_name: crate::init::prelude::Name,
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.SimprocDeclExtState")]
#[derive(LeanInhabited)]
#[lean(default = <SimprocDeclExtState as SimprocDeclExtStateApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct SimprocDeclExtState {
    builtin: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    >,
    new_entries: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BuiltinSimprocs;
    pub struct SimprocDecl;
    pub struct SimprocDeclExtState;
}
