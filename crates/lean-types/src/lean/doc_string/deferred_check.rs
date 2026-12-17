//! Lean module `Lean.DocString.DeferredCheck`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Doc.DeferredCheck")]
pub struct DeferredCheck {
    site: DeferredCheckSite,
    index: lean_obj::Nat,
    source_string: lean_obj::LString,
    imports: lean_obj::LArray<crate::init::prelude::Name>,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    options: crate::lean::data::options::Options,
    check: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Doc.DeferredCheckSite")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <DeferredCheckSite as DeferredCheckSiteApi>::decl(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum DeferredCheckSite {
    Decl { name: crate::init::prelude::Name },
    ModuleDoc { n: lean_obj::Nat },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeferredCheck;
    pub struct DeferredCheckSite;
}
