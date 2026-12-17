//! Lean module `Lean.Server.References`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.DirectImports")]
pub struct DirectImports {
    ordered: lean_obj::LArray<ModuleImport>,
    index: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::init::prelude::Name,
        lean_obj::LArray<ModuleImport>,
    >,
}

#[lean_obj::lean_struct("Lean.Server.Ilean")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "version", get = version, ty = lean_obj::Nat)]
#[lean(field = "module", get = module, ty = crate::init::prelude::Name)]
#[lean(field = "directImports", get = direct_imports, ty = lean_obj::LArray<crate::lean::data::lsp::internal::ImportInfo>)]
#[lean(field = "references", get = references, ty = crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::data::lsp::internal::RefIdent, crate::lean::data::lsp::internal::RefInfo>, via = crate::lean::data::lsp::internal::ModuleRefsJson)]
#[lean(field = "decls", get = decls, ty = crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, crate::lean::data::lsp::internal::DeclInfo>, via = crate::lean::data::lsp::internal::DeclsJson)]
#[lean(mk = <Ilean as IleanApi>::mk(version, module, direct_imports, references, decls))]
pub struct Ilean {
    version: lean_obj::Nat,
    module: crate::init::prelude::Name,
    direct_imports: lean_obj::LArray<crate::lean::data::lsp::internal::ImportInfo>,
    references: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::data::lsp::internal::RefIdent,
        crate::lean::data::lsp::internal::RefInfo,
    >,
    decls: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::LString,
        crate::lean::data::lsp::internal::DeclInfo,
    >,
}

#[lean_obj::lean_struct("Lean.Server.LoadedILean")]
pub struct LoadedILean {
    module_uri: lean_obj::LString,
    ilean_path: crate::init::system::file_path::FilePath,
    direct_imports: DirectImports,
    refs: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::data::lsp::internal::RefIdent,
        crate::lean::data::lsp::internal::RefInfo,
    >,
    decls: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::LString,
        crate::lean::data::lsp::internal::DeclInfo,
    >,
}

#[lean_obj::lean_struct("Lean.Server.ModuleImport")]
#[derive(LeanInhabited)]
#[lean(default = <ModuleImport as ModuleImportApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new(""), false, false, <crate::lean::data::lsp::extra::LeanImportMetaKind as crate::derive::Inhabited>::default_value()))]
pub struct ModuleImport {
    module: crate::init::prelude::Name,
    uri: lean_obj::LString,
    is_all: bool,
    is_private: bool,
    #[lean(scalar = u8)]
    meta_kind: crate::lean::data::lsp::extra::LeanImportMetaKind,
}

#[lean_obj::lean_struct("Lean.Server.RefInfo")]
pub struct RefInfo {
    definition: crate::Option<Reference>,
    usages: lean_obj::LArray<Reference>,
}

#[lean_obj::lean_struct("Lean.Server.Reference")]
pub struct Reference {
    ident: crate::lean::data::lsp::internal::RefIdent,
    aliases: lean_obj::LArray<crate::lean::data::lsp::internal::RefIdent>,
    range: crate::lean::data::lsp::basic_aux::Range,
    stx: crate::init::prelude::Syntax,
    ci: crate::lean::elab::info_tree::types::ContextInfo,
    info: crate::lean::elab::info_tree::types::Info,
    is_binder: bool,
}

#[lean_obj::lean_struct("Lean.Server.References")]
#[derive(LeanInhabited)]
#[lean(default = <References as ReferencesApi>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, LoadedILean> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, LoadedILean>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf())), <crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, TransientWorkerILean> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, TransientWorkerILean>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf()))))]
pub struct References {
    ileans:
        crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, LoadedILean>,
    workers: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::init::prelude::Name,
        TransientWorkerILean,
    >,
}

#[lean_obj::lean_struct("Lean.Server.References.DocumentRefInfo")]
pub struct DocumentRefInfo {
    location: crate::lean::data::lsp::basic::Location,
    module: crate::init::prelude::Name,
    #[lean("parentInfo?")]
    parent_info_q: crate::Option<ParentDecl>,
}

#[lean_obj::lean_struct("Lean.Server.References.MatchedDefinition")]
pub struct MatchedDefinition<T0> {
    r#mod: crate::init::prelude::Name,
    mod_uri: lean_obj::LString,
    ident: T0,
    range: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_struct("Lean.Server.References.ParentDecl")]
pub struct ParentDecl {
    name: lean_obj::LString,
    range: crate::lean::data::lsp::basic_aux::Range,
    selection_range: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_struct("Lean.Server.TransientWorkerILean")]
pub struct TransientWorkerILean {
    module_uri: lean_obj::LString,
    version: lean_obj::Nat,
    direct_imports: DirectImports,
    #[lean("isSetupFailure?")]
    is_setup_failure_q: crate::Option<crate::Boxed<bool>>,
    refs: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::data::lsp::internal::RefIdent,
        crate::lean::data::lsp::internal::RefInfo,
    >,
    decls: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::LString,
        crate::lean::data::lsp::internal::DeclInfo,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DirectImports;
    pub struct Ilean;
    pub struct LoadedILean;
    pub struct ModuleImport;
    pub struct RefInfo;
    pub struct Reference;
    pub struct References;
    pub struct DocumentRefInfo;
    pub struct MatchedDefinition<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ParentDecl;
    pub struct TransientWorkerILean;
}
