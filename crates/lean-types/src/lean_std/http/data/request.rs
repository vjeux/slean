//! Lean module `Std.Http.Data.Request`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Http.Request")]
pub struct Request<T0> {
    line: Head,
    body: T0,
    extensions: crate::lean_std::http::data::extensions::Extensions,
}

#[lean_obj::lean_struct("Std.Http.Request.Head")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Head as HeadApi>::mk(<crate::lean_std::http::data::method::Method as crate::derive::Inhabited>::default_value(), <crate::lean_std::http::data::version::Version as crate::derive::Inhabited>::default_value(), <crate::lean_std::http::data::uri::basic::RequestTarget as crate::lean_std::http::data::uri::basic::RequestTargetApi>::asterisk_form(), <crate::lean_std::http::data::headers::Headers as crate::lean_std::http::data::headers::HeadersApi>::mk(<crate::lean_std::http::internal::index_multi_map::IndexMultiMap<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value> as crate::lean_std::http::internal::index_multi_map::IndexMultiMapApi<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value>>::mk(lean_obj::LArray::from_vec(vec![]), <crate::lean_std::data::hash_map::basic::HashMap<crate::lean_std::http::data::headers::name::Name, lean_obj::LArray<lean_obj::Nat>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean_std::http::data::headers::name::Name, lean_obj::LArray<lean_obj::Nat>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean_std::http::data::headers::name::Name, lean_obj::Obj>>::nil(); 16]))))))))]
pub struct Head {
    #[lean(scalar = u8)]
    method: crate::lean_std::http::data::method::Method,
    #[lean(scalar = u8)]
    version: crate::lean_std::http::data::version::Version,
    uri: crate::lean_std::http::data::uri::basic::RequestTarget,
    headers: crate::lean_std::http::data::headers::Headers,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Request<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Head;
}
