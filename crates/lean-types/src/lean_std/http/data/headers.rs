//! Lean module `Std.Http.Data.Headers`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Http.Headers", trivial)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Headers as HeadersApi>::mk(<crate::lean_std::http::internal::index_multi_map::IndexMultiMap<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value> as crate::lean_std::http::internal::index_multi_map::IndexMultiMapApi<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value>>::mk(lean_obj::LArray::from_vec(vec![]), <crate::lean_std::data::hash_map::basic::HashMap<crate::lean_std::http::data::headers::name::Name, lean_obj::LArray<lean_obj::Nat>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean_std::http::data::headers::name::Name, lean_obj::LArray<lean_obj::Nat>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj>>::nil(); 16])))))))]
pub struct Headers {
    map: crate::lean_std::http::internal::index_multi_map::IndexMultiMap<
        crate::lean_std::http::data::headers::name::Name,
        crate::lean_std::http::data::headers::value::Value,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Headers;
}

pub mod basic;
pub mod name;
pub mod value;
