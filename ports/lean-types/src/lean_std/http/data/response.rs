//! Lean module `Std.Http.Data.Response`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Std.Http.Response")]
pub struct Response<T0> {
    line: Head,
    body: T0,
    extensions: crate::lean_std::http::data::extensions::Extensions,
}

#[lean_obj::lean_struct("Std.Http.Response.Head")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Head as HeadApi>::mk(<crate::lean_std::http::data::status::Status as crate::lean_std::http::data::status::StatusApi>::ok(), crate::lean_std::http::data::version::Version::V11, <crate::lean_std::http::data::headers::Headers as crate::lean_std::http::data::headers::HeadersApi>::mk(<crate::lean_std::http::internal::multi_map::MultiMap<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value> as crate::lean_std::http::internal::multi_map::MultiMapApi<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value>>::mk(<lean_obj::LArray<crate::Prod<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value>>>::new()))))]
pub struct Head {
    status: crate::lean_std::http::data::status::Status,
    #[lean(scalar = u8)]
    version: crate::lean_std::http::data::version::Version,
    headers: crate::lean_std::http::data::headers::Headers,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Response<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Head;
}
