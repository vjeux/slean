//! Lean module `Std.Http.Data.Headers`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Std.Http.Headers", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <Headers as HeadersApi>::mk(<crate::lean_std::http::internal::multi_map::MultiMap<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value> as crate::lean_std::http::internal::multi_map::MultiMapApi<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value>>::mk(<lean_obj::LArray<crate::Prod<crate::lean_std::http::data::headers::name::Name, crate::lean_std::http::data::headers::value::Value>>>::new())))]
pub struct Headers {
    map: crate::lean_std::http::internal::multi_map::MultiMap<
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
