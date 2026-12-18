//! Lean module `Lake.Config.Cache`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.Cache", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <Cache as CacheApi>::mk(<crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value()))]
pub struct Cache {
    dir: crate::init::system::file_path::FilePath,
}

#[lean_obj::lean_struct(
    "Lake.CacheOutput",
    ctor = "_private.Lake.Config.Cache.0.Lake.CacheOutput.mk"
)]
#[derive(LeanInhabited)]
#[lean(default = <CacheOutput as CacheOutputApi>::mk(<crate::lean::data::json::basic::Json as crate::derive::Inhabited>::default_value(), <crate::Option<CacheServiceName> as crate::OptionApi<_>>::none(), <crate::Option<CacheServiceScope> as crate::OptionApi<_>>::none()))]
pub struct CacheOutput {
    data: crate::lean::data::json::basic::Json,
    #[lean("service?")]
    service_q: crate::Option<CacheServiceName>,
    #[lean("scope?")]
    scope_q: crate::Option<CacheServiceScope>,
}

#[lean_obj::lean_enum("Lake.CacheServiceKind")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = crate::lake::config::cache::CacheServiceKind::Reservoir)]
pub enum CacheServiceKind {
    Reservoir,
    S3,
}

#[lean_obj::lean_struct(
    "Lake.CacheServiceName",
    ctor = "_private.Lake.Config.Cache.0.Lake.CacheServiceName.mk",
    trivial
)]
pub struct CacheServiceName {
    raw: lean_obj::LString,
}

#[lean_obj::lean_struct(
    "Lake.CacheServiceScope",
    ctor = "_private.Lake.Config.Cache.0.Lake.CacheServiceScope.mk",
    trivial
)]
pub struct CacheServiceScope {
    r#impl: CacheServiceScopeImpl,
}

#[lean_obj::lean_enum("_private.Lake.Config.Cache.0.Lake.CacheServiceScopeImpl")]
#[lean(skip(Elim))]
pub enum CacheServiceScopeImpl {
    None,
    Str { s: lean_obj::LString },
    Repo { s: lean_obj::LString },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cache;
    pub struct CacheOutput;
    pub struct CacheServiceName;
    pub struct CacheServiceScope;
    pub struct CacheServiceScopeImpl;
}
