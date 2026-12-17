//! Lean module `Lean.Data.Lsp.Internal`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.DeclInfo")]
pub struct DeclInfo {
    range_start_pos_line: lean_obj::Nat,
    range_start_pos_character: lean_obj::Nat,
    range_end_pos_line: lean_obj::Nat,
    range_end_pos_character: lean_obj::Nat,
    selection_range_start_pos_line: lean_obj::Nat,
    selection_range_start_pos_character: lean_obj::Nat,
    selection_range_end_pos_line: lean_obj::Nat,
    selection_range_end_pos_character: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Lsp.ImportInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ImportInfo as ImportInfoApi>::mk(lean_obj::LString::new(""), false, false, false))]
pub struct ImportInfo {
    module: lean_obj::LString,
    is_private: bool,
    is_all: bool,
    is_meta: bool,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanDeclIdent")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanDeclIdent {
    module: crate::init::prelude::Name,
    decl: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanILeanHeaderSetupInfoParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanILeanHeaderSetupInfoParams {
    version: lean_obj::Nat,
    is_setup_failure: bool,
    direct_imports: lean_obj::LArray<ImportInfo>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanIdentifier")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanIdentifier {
    module: crate::init::prelude::Name,
    decl: crate::init::prelude::Name,
    is_exact_match: bool,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanIleanInfoParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "version", get = version, ty = lean_obj::Nat)]
#[lean(field = "references", get = references, ty = crate::lean_std::data::tree_map::basic::TreeMap<RefIdent, RefInfo>, via = ModuleRefsJson)]
#[lean(field = "decls", get = decls, ty = crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, DeclInfo>, via = DeclsJson)]
#[lean(mk = <LeanIleanInfoParams as LeanIleanInfoParamsApi>::mk(version, references, decls))]
pub struct LeanIleanInfoParams {
    version: lean_obj::Nat,
    references: crate::lean_std::data::tree_map::basic::TreeMap<RefIdent, RefInfo>,
    decls: crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, DeclInfo>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanImportClosureParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanImportClosureParams {
    import_closure: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanLocationLink")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "originSelectionRange?", get = to_location_link.origin_selection_range_q, ty = crate::Option<crate::lean::data::lsp::basic_aux::Range>)]
#[lean(field = "targetUri", get = to_location_link.target_uri, ty = lean_obj::LString)]
#[lean(field = "targetRange", get = to_location_link.target_range, ty = crate::lean::data::lsp::basic_aux::Range)]
#[lean(field = "targetSelectionRange", get = to_location_link.target_selection_range, ty = crate::lean::data::lsp::basic_aux::Range)]
#[lean(field = "ident?", get = ident_q, ty = crate::Option<LeanDeclIdent>)]
#[lean(field = "isDefault", get = is_default, ty = bool)]
#[lean(mk = <LeanLocationLink as LeanLocationLinkApi>::mk(<crate::lean::data::lsp::basic::LocationLink as crate::lean::data::lsp::basic::LocationLinkApi>::mk(origin_selection_range_q, target_uri, target_range, target_selection_range), ident_q, is_default))]
pub struct LeanLocationLink {
    to_location_link: crate::lean::data::lsp::basic::LocationLink,
    #[lean("ident?")]
    ident_q: crate::Option<LeanDeclIdent>,
    is_default: bool,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanModuleQuery")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanModuleQuery {
    identifier: lean_obj::LString,
    open_namespaces: lean_obj::LArray<OpenNamespace>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanQueryModuleParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanQueryModuleParams {
    #[lean("sourceRequestID")]
    source_request_id: crate::lean::data::json_rpc::RequestID,
    queries: lean_obj::LArray<LeanModuleQuery>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanQueryModuleResponse", trivial)]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = <LeanQueryModuleResponse as LeanQueryModuleResponseApi>::mk(<lean_obj::LArray<lean_obj::LArray<LeanIdentifier>>>::new()))]
#[lean(field = "queryResults", get = query_results, ty = lean_obj::LArray<lean_obj::LArray<LeanIdentifier>>)]
pub struct LeanQueryModuleResponse {
    query_results: lean_obj::LArray<lean_obj::LArray<LeanIdentifier>>,
}

#[lean_obj::lean_struct("Lean.Lsp.LeanStaleDependencyParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct LeanStaleDependencyParams {
    stale_dependency: lean_obj::LString,
}

#[lean_obj::lean_enum("Lean.Lsp.OpenNamespace")]
#[derive(LeanToJson, LeanFromJson)]
pub enum OpenNamespace {
    AllExcept {
        namespace: crate::init::prelude::Name,
        exceptions: lean_obj::LArray<crate::init::prelude::Name>,
    },
    Renamed {
        from: crate::init::prelude::Name,
        to: crate::init::prelude::Name,
    },
}

#[lean_obj::lean_enum("Lean.Lsp.RefIdent")]
#[derive(LeanBEq, LeanHashable, LeanInhabited, LeanOrd)]
#[lean(default = <RefIdent as RefIdentApi>::r#const(lean_obj::LString::new(""), lean_obj::LString::new("")))]
pub enum RefIdent {
    Const {
        module_name: lean_obj::LString,
        ident_name: lean_obj::LString,
    },
    Fvar {
        module_name: lean_obj::LString,
        id: lean_obj::LString,
    },
}

#[lean_obj::lean_enum("Lean.Lsp.RefIdent.RefIdentJsonRepr")]
#[derive(LeanToJson, LeanFromJson)]
pub enum RefIdentJsonRepr {
    C {
        m: lean_obj::LString,
        n: lean_obj::LString,
    },
    F {
        m: lean_obj::LString,
        i: lean_obj::LString,
    },
}

#[lean_obj::lean_struct("Lean.Lsp.RefInfo")]
pub struct RefInfo {
    #[lean("definition?")]
    definition_q: crate::Option<Location>,
    usages: lean_obj::LArray<Location>,
}

#[lean_obj::lean_struct("Lean.Lsp.RefInfo.Location", ctor = "Lean.Lsp.RefInfo.Location.mk'")]
#[derive(LeanInhabited)]
#[lean(default = <Location as LocationApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::LString::new("")))]
pub struct Location {
    start_pos_line: lean_obj::Nat,
    start_pos_character: lean_obj::Nat,
    end_pos_line: lean_obj::Nat,
    end_pos_character: lean_obj::Nat,
    parent_decl: lean_obj::LString,
}

/// `Hash`/`Eq` of [`RefIdent`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::RefIdent {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<RefIdent as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <RefIdent as lean_obj::Value>::cast_ref(a),
            <RefIdent as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeclInfo;
    pub struct ImportInfo;
    pub struct LeanDeclIdent;
    pub struct LeanILeanHeaderSetupInfoParams;
    pub struct LeanIdentifier;
    pub struct LeanIleanInfoParams;
    pub struct LeanImportClosureParams;
    pub struct LeanLocationLink;
    pub struct LeanModuleQuery;
    pub struct LeanQueryModuleParams;
    pub struct LeanQueryModuleResponse;
    pub struct LeanStaleDependencyParams;
    pub struct OpenNamespace;
    pub struct RefIdent;
    pub struct RefIdentJsonRepr;
    pub struct RefInfo;
    pub struct Location;
}

/// `Lean.Lsp.ModuleRefs`'s JSON instances (Lean/Data/Lsp/Internal.lean), hand-written there (keyed
/// by each identifier's compressed JSON), the runtime's port: other types' fields reach them
/// through this wrapper (lean-derive's `via`: `W(field)` to write, `W.0` read).
pub struct ModuleRefsJson<T = crate::lean_std::data::tree_map::basic::TreeMap<RefIdent, RefInfo>>(
    pub T,
);

impl crate::derive::ToJson
    for ModuleRefsJson<&crate::lean_std::data::tree_map::basic::TreeMap<RefIdent, RefInfo>>
{
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::module_refs_to_json(lean_obj::Value::as_obj(self.0))
    }
}

impl crate::derive::FromJson for ModuleRefsJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        R::module_refs_from_json(j).map(|o| Self(lean_obj::Value::from_obj(o)))
    }
}

/// `Lean.Lsp.Decls`'s JSON instances (Lean/Data/Lsp/Internal.lean), the runtime's port: other
/// types' fields reach them through this wrapper (lean-derive's `via`).
pub struct DeclsJson<
    T = crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, DeclInfo>,
>(pub T);

impl crate::derive::ToJson
    for DeclsJson<&crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, DeclInfo>>
{
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::decls_to_json(lean_obj::Value::as_obj(self.0))
    }
}

impl crate::derive::FromJson for DeclsJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        R::decls_from_json(j).map(|o| Self(lean_obj::Value::from_obj(o)))
    }
}
