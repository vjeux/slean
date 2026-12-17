//! Lean module `Lean.Meta.Tactic.Simp.SimpCongrTheorems`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.SimpCongrTheorem")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <SimpCongrTheorem as SimpCongrTheoremApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<lean_obj::Nat>>::new(), lean_obj::Nat::from_u64(0)))]
pub struct SimpCongrTheorem {
    theorem_name: crate::init::prelude::Name,
    fun_name: crate::init::prelude::Name,
    hypotheses_pos: lean_obj::LArray<lean_obj::Nat>,
    priority: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.SimpCongrTheorems", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <SimpCongrTheorems as SimpCongrTheoremsApi>::mk(<crate::lean::data::s_map::SMap<crate::init::prelude::Name, crate::List<SimpCongrTheorem>> as crate::lean::data::s_map::SMapApi<crate::init::prelude::Name, crate::List<SimpCongrTheorem>>>::mk(true, <crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, crate::List<SimpCongrTheorem>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, crate::List<SimpCongrTheorem>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))))))]
#[lean(borrowed(Repr))]
pub struct SimpCongrTheorems {
    lemmas:
        crate::lean::data::s_map::SMap<crate::init::prelude::Name, crate::List<SimpCongrTheorem>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SimpCongrTheorem;
    pub struct SimpCongrTheorems;
}
