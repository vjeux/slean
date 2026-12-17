//! Lean module `Lean.Meta.Tactic.Lets`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.ExtractLets.LocalDecl'")]
pub struct LocalDecl_ {
    decl: crate::lean::local_context::LocalDecl,
    is_let: bool,
}

#[lean_obj::lean_struct("Lean.Meta.ExtractLets.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), lean_obj::LArray::from_vec(vec![]), lean_obj::Value::into_obj(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Obj, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Obj, lean_obj::Obj>>::nil(); 16])))))]
pub struct State {
    given_names: crate::List<crate::init::prelude::Name>,
    decls: lean_obj::LArray<LocalDecl_>,
    value_map: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LocalDecl_;
    pub struct State;
}
