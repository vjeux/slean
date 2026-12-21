//! The facet configurations of `Lake/Build/Module.lean` (spec 002 FR16) and the module kind's
//! initial facet map (see `facets_small` for the shape). Lambdas of the source are closures of
//! their compiled symbols, over the fixed arguments compiled Lean gives them: an inner closure,
//! an artifact extension, the missing-artifact error, the module kind, the data kind.

use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Obj, Value};

use super::facets_small::facet_config;

lean_obj::global! {
    /// `Lake.Module.keyword`.
    pub static MODULE_KEYWORD: Obj = "l_Lake_Module_keyword";
    /// `Lake.instDataKindFilePath`.
    pub static DATA_KIND_FILE_PATH: Obj = "l_Lake_instDataKindFilePath";
    /// `Lake.instDataKindDynlib`.
    pub static DATA_KIND_DYNLIB: Obj = "l_Lake_instDataKindDynlib";
    /// `Lake.Module.inputFacet`.
    pub static FACET_INPUT: Obj = "l_Lake_Module_inputFacet";
    /// `Lake.Module.leanFacet`.
    pub static FACET_LEAN: Obj = "l_Lake_Module_leanFacet";
    /// `Lake.Module.headerFacet`.
    pub static FACET_HEADER: Obj = "l_Lake_Module_headerFacet";
    /// `Lake.Module.importsFacet`.
    pub static FACET_IMPORTS: Obj = "l_Lake_Module_importsFacet";
    /// `Lake.Module.transImportsFacet`.
    pub static FACET_TRANS_IMPORTS: Obj = "l_Lake_Module_transImportsFacet";
    /// `Lake.Module.precompileImportsFacet`.
    pub static FACET_PRECOMPILE_IMPORTS: Obj = "l_Lake_Module_precompileImportsFacet";
    /// `Lake.Module.importInfoFacet`.
    pub static FACET_IMPORT_INFO: Obj = "l_Lake_Module_importInfoFacet";
    /// `Lake.Module.elabImportInfoFacet`.
    pub static FACET_ELAB_IMPORT_INFO: Obj = "l_Lake_Module_elabImportInfoFacet";
    /// `Lake.Module.exportInfoFacet`.
    pub static FACET_EXPORT_INFO: Obj = "l_Lake_Module_exportInfoFacet";
    /// `Lake.Module.irSigExportInfoFacet`.
    pub static FACET_IR_SIG_EXPORT_INFO: Obj = "l_Lake_Module_irSigExportInfoFacet";
    /// `Lake.Module.metaExportInfoFacet`.
    pub static FACET_META_EXPORT_INFO: Obj = "l_Lake_Module_metaExportInfoFacet";
    /// `Lake.Module.importArtsFacet`.
    pub static FACET_IMPORT_ARTS: Obj = "l_Lake_Module_importArtsFacet";
    /// `Lake.Module.importAllArtsFacet`.
    pub static FACET_IMPORT_ALL_ARTS: Obj = "l_Lake_Module_importAllArtsFacet";
    /// `Lake.Module.presetupFacet`.
    pub static FACET_PRESETUP: Obj = "l_Lake_Module_presetupFacet";
    /// `Lake.Module.depTraceFacet`.
    pub static FACET_DEP_TRACE: Obj = "l_Lake_Module_depTraceFacet";
    /// `Lake.Module.depHashFacet`.
    pub static FACET_DEP_HASH: Obj = "l_Lake_Module_depHashFacet";
    /// `Lake.Module.depsFacet`.
    pub static FACET_DEPS: Obj = "l_Lake_Module_depsFacet";
    /// `Lake.Module.setupFacet`.
    pub static FACET_SETUP: Obj = "l_Lake_Module_setupFacet";
    /// `Lake.Module.ltarFacet`.
    pub static FACET_LTAR: Obj = "l_Lake_Module_ltarFacet";
    /// `Lake.Module.elabArtsFacet`.
    pub static FACET_ELAB_ARTS: Obj = "l_Lake_Module_elabArtsFacet";
    /// `Lake.Module.oleanFacet`.
    pub static FACET_OLEAN: Obj = "l_Lake_Module_oleanFacet";
    /// `Lake.Module.oleanServerFacet`.
    pub static FACET_OLEAN_SERVER: Obj = "l_Lake_Module_oleanServerFacet";
    /// `Lake.Module.oleanPrivateFacet`.
    pub static FACET_OLEAN_PRIVATE: Obj = "l_Lake_Module_oleanPrivateFacet";
    /// `Lake.Module.ileanFacet`.
    pub static FACET_ILEAN: Obj = "l_Lake_Module_ileanFacet";
    /// `Lake.Module.irArtsFacet`.
    pub static FACET_IR_ARTS: Obj = "l_Lake_Module_irArtsFacet";
    /// `Lake.Module.leanArtsFacet`.
    pub static FACET_LEAN_ARTS: Obj = "l_Lake_Module_leanArtsFacet";
    /// `Lake.Module.irSigFacet`.
    pub static FACET_IR_SIG: Obj = "l_Lake_Module_irSigFacet";
    /// `Lake.Module.irFacet`.
    pub static FACET_IR: Obj = "l_Lake_Module_irFacet";
    /// `Lake.Module.cFacet`.
    pub static FACET_C: Obj = "l_Lake_Module_cFacet";
    /// `Lake.Module.bcFacet`.
    pub static FACET_BC: Obj = "l_Lake_Module_bcFacet";
    /// `Lake.Module.coExportFacet`.
    pub static FACET_CO_EXPORT: Obj = "l_Lake_Module_coExportFacet";
    /// `Lake.Module.coNoExportFacet`.
    pub static FACET_CO_NO_EXPORT: Obj = "l_Lake_Module_coNoExportFacet";
    /// `Lake.Module.coFacet`.
    pub static FACET_CO: Obj = "l_Lake_Module_coFacet";
    /// `Lake.Module.bcoFacet`.
    pub static FACET_BCO: Obj = "l_Lake_Module_bcoFacet";
    /// `Lake.Module.oExportFacet`.
    pub static FACET_O_EXPORT: Obj = "l_Lake_Module_oExportFacet";
    /// `Lake.Module.oNoExportFacet`.
    pub static FACET_O_NO_EXPORT: Obj = "l_Lake_Module_oNoExportFacet";
    /// `Lake.Module.oFacet`.
    pub static FACET_O: Obj = "l_Lake_Module_oFacet";
    /// `Lake.Module.linkInfoExportFacet`.
    pub static FACET_LINK_INFO_EXPORT: Obj = "l_Lake_Module_linkInfoExportFacet";
    /// `Lake.Module.linkInfoNoExportFacet`.
    pub static FACET_LINK_INFO_NO_EXPORT: Obj = "l_Lake_Module_linkInfoNoExportFacet";
    /// `Lake.Module.dynlibFacet`.
    pub static FACET_DYNLIB: Obj = "l_Lake_Module_dynlibFacet";
}

lean_obj::import! {
    pap fn fetch_rec_fetch_input() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recFetchInput___boxed" / 8;
    pap fn format_input_facet_config_lam_0() -> Closure = "l_Lake_Module_inputFacetConfig___lam__0___boxed" / 2;
    pap fn fetch_rec_parse_imports() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recParseImports___boxed" / 8;
    pap fn fetch_rec_compute_trans_imports() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recComputeTransImports___boxed" / 8;
    pap fn fetch_rec_compute_precompile_imports() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recComputePrecompileImports___boxed" / 8;
    pap fn fetch_compute_export_info() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_computeExportInfo___boxed" / 8;
    pap fn format_export_info_facet_config_lam_0() -> Closure = "l_Lake_Module_exportInfoFacetConfig___lam__0___boxed" / 2;
    pap fn fetch_compute_meta_export_info() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_computeMetaExportInfo___boxed" / 8;
    pap fn fetch_rec_fetch_pre_setup() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recFetchPreSetup___boxed" / 8;
    pap fn format_presetup_facet_config_lam_0() -> Closure = "l_Lake_Module_presetupFacetConfig___lam__0___boxed" / 2;
    pap fn format_dep_trace_facet_config_lam_0() -> Closure = "l_Lake_Module_depTraceFacetConfig___lam__0___boxed" / 2;
    pap fn fetch_deps() -> Closure = "l_Lake_Module_depsFacetConfig___lam__0___boxed" / 8;
    pap fn format_deps_facet_config_lam_1() -> Closure = "l_Lake_Module_depsFacetConfig___lam__1___boxed" / 2;
    pap fn fetch_rec_fetch_setup() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recFetchSetup___boxed" / 8;
    pap fn fetch_rec_build_ltar() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recBuildLtar___boxed" / 8;
    pap fn fetch_rec_build_elab_arts() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recBuildElabArts___boxed" / 8;
    pap fn fetch_rec_build_i_r_arts() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recBuildIRArts___boxed" / 8;
    pap fn fetch_lean_arts() -> Closure = "l_Lake_Module_leanArtsFacetConfig___lam__0___boxed" / 8;
    pap fn fetch_rec_build_lean_c_to_o_export() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recBuildLeanCToOExport___boxed" / 8;
    pap fn fetch_rec_build_lean_c_to_o_no_export() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recBuildLeanCToONoExport___boxed" / 8;
    pap fn fetch_co() -> Closure = "l_Lake_Module_coFacetConfig___lam__0___boxed" / 8;
    pap fn fetch_rec_build_lean_bc_to_o() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recBuildLeanBcToO___boxed" / 8;
    pap fn fetch_o_export() -> Closure = "l_Lake_Module_oExportFacetConfig___lam__0___boxed" / 8;
    pap fn fetch_o_no_export() -> Closure = "l_Lake_Module_oNoExportFacetConfig___lam__0___boxed" / 8;
    pap fn fetch_o() -> Closure = "l_Lake_Module_oFacetConfig___lam__0___boxed" / 8;
    pap fn fetch_link_info_export() -> Closure = "l_Lake_Module_linkInfoExportFacetConfig___lam__0___boxed" / 8;
    pap fn format_link_info_export_facet_config_lam_1() -> Closure = "l_Lake_Module_linkInfoExportFacetConfig___lam__1___boxed" / 2;
    pap fn fetch_link_info_no_export() -> Closure = "l_Lake_Module_linkInfoNoExportFacetConfig___lam__0___boxed" / 8;
    pap fn fetch_rec_build_dynlib() -> Closure = "l___private_Lake_Build_Module_0__Lake_Module_recBuildDynlib___boxed" / 8;
    pap fn lean_inner() -> Closure = "l_Lake_Module_leanFacetConfig___lam__0" / 1;
    pap fn lean_fetch(inner: Obj, kind: Obj) -> Closure = "l_Lake_Module_leanFacetConfig___lam__1___boxed" / 10;
    pap fn header_inner() -> Closure = "l_Lake_Module_headerFacetConfig___lam__0" / 1;
    pap fn header_fetch(inner: Obj, unit: Obj) -> Closure = "l_Lake_Module_headerFacetConfig___lam__1___boxed" / 10;
    pap fn import_arts_inner() -> Closure = "l_Lake_Module_importArtsFacetConfig___lam__0" / 1;
    pap fn import_arts_fetch(inner: Obj, unit: Obj) -> Closure = "l_Lake_Module_importArtsFacetConfig___lam__1___boxed" / 10;
    pap fn import_all_arts_inner() -> Closure = "l_Lake_Module_importAllArtsFacetConfig___lam__0" / 1;
    pap fn import_all_arts_fetch(inner: Obj, unit: Obj) -> Closure = "l_Lake_Module_importAllArtsFacetConfig___lam__1___boxed" / 10;
    pap fn dep_trace_inner() -> Closure = "l_Lake_Module_depTraceFacetConfig___lam__1" / 1;
    pap fn dep_trace_fetch(inner: Obj, unit: Obj) -> Closure = "l_Lake_Module_depTraceFacetConfig___lam__2___boxed" / 10;
    pap fn dep_hash_inner() -> Closure = "l_Lake_Module_depHashFacetConfig___lam__0" / 1;
    pap fn dep_hash_fetch(inner: Obj, unit: Obj) -> Closure = "l_Lake_Module_depHashFacetConfig___lam__1___boxed" / 10;
    pap fn olean_fetch(ext: Obj, kind: Obj, data_kind: Obj) -> Closure = "l_Lake_Module_oleanFacetConfig___lam__1___boxed" / 11;
    pap fn olean_server_fetch(ext: Obj, err: Obj, kind: Obj, data_kind: Obj) -> Closure = "l_Lake_Module_oleanServerFacetConfig___lam__1___boxed" / 12;
    pap fn olean_private_fetch(ext: Obj, err: Obj, kind: Obj, data_kind: Obj) -> Closure = "l_Lake_Module_oleanPrivateFacetConfig___lam__1___boxed" / 12;
    pap fn ilean_fetch(data_kind: Obj) -> Closure = "l_Lake_Module_ileanFacetConfig___lam__1___boxed" / 9;
    pap fn ir_sig_fetch(ext: Obj, err: Obj, kind: Obj, data_kind: Obj) -> Closure = "l_Lake_Module_irSigFacetConfig___lam__1___boxed" / 12;
    pap fn ir_fetch(ext: Obj, err: Obj, kind: Obj, data_kind: Obj) -> Closure = "l_Lake_Module_irFacetConfig___lam__1___boxed" / 12;
    pap fn c_fetch(data_kind: Obj) -> Closure = "l_Lake_Module_cFacetConfig___lam__1___boxed" / 9;
    pap fn bc_fetch(data_kind: Obj) -> Closure = "l_Lake_Module_bcFacetConfig___lam__1___boxed" / 9;
}

fn g(x: &'static lean_obj::ffi::Global<Obj>) -> Obj {
    x.get().clone()
}

fn s(x: &str) -> Obj {
    LString::new(x).into_obj()
}

/// The fetch closure of a facet whose source fetch is a lambda over fixed arguments.
fn fixed_fetch(facet: &str) -> Obj {
    let (kw, fp) = (|| g(&MODULE_KEYWORD), || g(&DATA_KIND_FILE_PATH));
    let unit = Obj::boxed(0);
    let c = match facet {
        "lean" => lean_fetch(lean_inner().into_obj(), fp()),
        "header" => header_fetch(header_inner().into_obj(), unit),
        "importArts" => import_arts_fetch(import_arts_inner().into_obj(), unit),
        "importAllArts" => import_all_arts_fetch(import_all_arts_inner().into_obj(), unit),
        "depTrace" => dep_trace_fetch(dep_trace_inner().into_obj(), unit),
        "depHash" => dep_hash_fetch(dep_hash_inner().into_obj(), unit),
        "olean" => olean_fetch(s("olean"), kw(), fp()),
        "oleanServer" => olean_server_fetch(
            s("olean.server"),
            s("No server olean generated. Ensure the module system is enabled."),
            kw(),
            fp(),
        ),
        "oleanPrivate" => olean_private_fetch(
            s("olean.private"),
            s("No private olean generated. Ensure the module system is enabled."),
            kw(),
            fp(),
        ),
        "ilean" => ilean_fetch(fp()),
        "irSig" => ir_sig_fetch(
            s("ir.sig"),
            s("No `.ir.sig` generated. Ensure the module system is enabled."),
            kw(),
            fp(),
        ),
        "ir" => ir_fetch(
            s("ir"),
            s("No `.ir` generated. Ensure the module system is enabled."),
            kw(),
            fp(),
        ),
        "c" => c_fetch(fp()),
        "bc" => bc_fetch(fp()),
        _ => unreachable!("no fixed fetch for {facet}"),
    };
    c.into_obj()
}

macro_rules! configs {
    ($($(#[$f_lean:meta])* $f:ident / $st:ident: $facet:literal = $fetch:expr, $out:expr, $fmt:expr, $b:literal, $m:expr;)*) => {$(
        static $st: LeanLazy<Obj> = LeanLazy::new(|| facet_config(g(&MODULE_KEYWORD), $fetch, $out, $fmt, $b, $m));
        #[doc = concat!("`Lake.Module.", $facet, "FacetConfig`.")]
        $(#[$f_lean])* pub fn $f() -> Obj {
            $st.get().clone()
        }
    )*};
}

configs! {
    #[lean_obj::lean_export("Lake.Module.inputFacetConfig", module = "Lake.Build.Module")] module_input_facet_config / CONFIG_INPUT: "input" = fetch_rec_fetch_input().into_obj(), Obj::boxed(0), format_input_facet_config_lam_0().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.leanFacetConfig", module = "Lake.Build.Module")] module_lean_facet_config / CONFIG_LEAN: "lean" = fixed_fetch("lean"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.headerFacetConfig", module = "Lake.Build.Module")] module_header_facet_config / CONFIG_HEADER: "header" = fixed_fetch("header"), Obj::boxed(0), format_q_header_facet_config().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.importsFacetConfig", module = "Lake.Build.Module")] module_imports_facet_config / CONFIG_IMPORTS: "imports" = fetch_rec_parse_imports().into_obj(), Obj::boxed(0), format_q_imports_facet_config().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.transImportsFacetConfig", module = "Lake.Build.Module")] module_trans_imports_facet_config / CONFIG_TRANS_IMPORTS: "transImports" = fetch_rec_compute_trans_imports().into_obj(), Obj::boxed(0), format_q_imports_facet_config().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.precompileImportsFacetConfig", module = "Lake.Build.Module")] module_precompile_imports_facet_config / CONFIG_PRECOMPILE_IMPORTS: "precompileImports" = fetch_rec_compute_precompile_imports().into_obj(), Obj::boxed(0), format_q_imports_facet_config().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.elabImportInfoFacetConfig", module = "Lake.Build.Module")] module_elab_import_info_facet_config / CONFIG_ELAB_IMPORT_INFO: "elabImportInfo" = fetch_elab_import_info(Obj::boxed(0)).into_obj(), Obj::boxed(0), format_import_info_facet_config_lam_0().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.irSigExportInfoFacetConfig", module = "Lake.Build.Module")] module_ir_sig_export_info_facet_config / CONFIG_IR_SIG_EXPORT_INFO: "irSigExportInfo" = fetch_compute_export_info().into_obj(), Obj::boxed(0), format_export_info_facet_config_lam_0().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.exportInfoFacetConfig", module = "Lake.Build.Module")] module_export_info_facet_config / CONFIG_EXPORT_INFO: "exportInfo" = fetch_compute_export_info().into_obj(), Obj::boxed(0), format_export_info_facet_config_lam_0().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.metaExportInfoFacetConfig", module = "Lake.Build.Module")] module_meta_export_info_facet_config / CONFIG_META_EXPORT_INFO: "metaExportInfo" = fetch_compute_meta_export_info().into_obj(), Obj::boxed(0), format_meta_export_info_facet_config_lam_0().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.importArtsFacetConfig", module = "Lake.Build.Module")] module_import_arts_facet_config / CONFIG_IMPORT_ARTS: "importArts" = fixed_fetch("importArts"), Obj::boxed(0), format_q_import_arts_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.importAllArtsFacetConfig", module = "Lake.Build.Module")] module_import_all_arts_facet_config / CONFIG_IMPORT_ALL_ARTS: "importAllArts" = fixed_fetch("importAllArts"), Obj::boxed(0), format_q_import_arts_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.presetupFacetConfig", module = "Lake.Build.Module")] module_presetup_facet_config / CONFIG_PRESETUP: "presetup" = fetch_rec_fetch_pre_setup().into_obj(), Obj::boxed(0), format_presetup_facet_config_lam_0().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.depTraceFacetConfig", module = "Lake.Build.Module")] module_dep_trace_facet_config / CONFIG_DEP_TRACE: "depTrace" = fixed_fetch("depTrace"), Obj::boxed(0), format_dep_trace_facet_config_lam_0().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.depHashFacetConfig", module = "Lake.Build.Module")] module_dep_hash_facet_config / CONFIG_DEP_HASH: "depHash" = fixed_fetch("depHash"), Obj::boxed(0), format_q_dep_hash_facet_config().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.depsFacetConfig", module = "Lake.Build.Module")] module_deps_facet_config / CONFIG_DEPS: "deps" = fetch_deps().into_obj(), Obj::boxed(0), format_deps_facet_config_lam_1().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.setupFacetConfig", module = "Lake.Build.Module")] module_setup_facet_config / CONFIG_SETUP: "setup" = fetch_rec_fetch_setup().into_obj(), Obj::boxed(0), format_q_setup_facet_config().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.ltarFacetConfig", module = "Lake.Build.Module")] module_ltar_facet_config / CONFIG_LTAR: "ltar" = fetch_rec_build_ltar().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.elabArtsFacetConfig", module = "Lake.Build.Module")] module_elab_arts_facet_config / CONFIG_ELAB_ARTS: "elabArts" = fetch_rec_build_elab_arts().into_obj(), Obj::boxed(0), format_elab_arts_facet_config_lam_0().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.oleanFacetConfig", module = "Lake.Build.Module")] module_olean_facet_config / CONFIG_OLEAN: "olean" = fixed_fetch("olean"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.oleanServerFacetConfig", module = "Lake.Build.Module")] module_olean_server_facet_config / CONFIG_OLEAN_SERVER: "oleanServer" = fixed_fetch("oleanServer"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.oleanPrivateFacetConfig", module = "Lake.Build.Module")] module_olean_private_facet_config / CONFIG_OLEAN_PRIVATE: "oleanPrivate" = fixed_fetch("oleanPrivate"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.ileanFacetConfig", module = "Lake.Build.Module")] module_ilean_facet_config / CONFIG_ILEAN: "ilean" = fixed_fetch("ilean"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.irArtsFacetConfig", module = "Lake.Build.Module")] module_ir_arts_facet_config / CONFIG_IR_ARTS: "irArts" = fetch_rec_build_i_r_arts().into_obj(), Obj::boxed(0), format_elab_arts_facet_config_lam_0().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.leanArtsFacetConfig", module = "Lake.Build.Module")] module_lean_arts_facet_config / CONFIG_LEAN_ARTS: "leanArts" =
        fetch_lean_arts().into_obj()
    , Obj::boxed(0), format_elab_arts_facet_config_lam_0().into_obj(), true,  false ;
    #[lean_obj::lean_export("Lake.Module.irSigFacetConfig", module = "Lake.Build.Module")] module_ir_sig_facet_config / CONFIG_IR_SIG: "irSig" = fixed_fetch("irSig"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.irFacetConfig", module = "Lake.Build.Module")] module_ir_facet_config / CONFIG_IR: "ir" = fixed_fetch("ir"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.cFacetConfig", module = "Lake.Build.Module")] module_c_facet_config / CONFIG_C: "c" = fixed_fetch("c"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.bcFacetConfig", module = "Lake.Build.Module")] module_bc_facet_config / CONFIG_BC: "bc" = fixed_fetch("bc"), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.coExportFacetConfig", module = "Lake.Build.Module")] module_co_export_facet_config / CONFIG_CO_EXPORT: "coExport" = fetch_rec_build_lean_c_to_o_export().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.coNoExportFacetConfig", module = "Lake.Build.Module")] module_co_no_export_facet_config / CONFIG_CO_NO_EXPORT: "coNoExport" = fetch_rec_build_lean_c_to_o_no_export().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.coFacetConfig", module = "Lake.Build.Module")] module_co_facet_config / CONFIG_CO: "co" = fetch_co().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, false;
    #[lean_obj::lean_export("Lake.Module.bcoFacetConfig", module = "Lake.Build.Module")] module_bco_facet_config / CONFIG_BCO: "bco" = fetch_rec_build_lean_bc_to_o().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, true;
    #[lean_obj::lean_export("Lake.Module.oExportFacetConfig", module = "Lake.Build.Module")] module_o_export_facet_config / CONFIG_O_EXPORT: "oExport" = fetch_o_export().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, false;
    #[lean_obj::lean_export("Lake.Module.oNoExportFacetConfig", module = "Lake.Build.Module")] module_o_no_export_facet_config / CONFIG_O_NO_EXPORT: "oNoExport" = fetch_o_no_export().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, false;
    #[lean_obj::lean_export("Lake.Module.oFacetConfig", module = "Lake.Build.Module")] module_o_facet_config / CONFIG_O: "o" = fetch_o().into_obj(), g(&DATA_KIND_FILE_PATH), format_q_lean_facet_config().into_obj(), true, false;
    #[lean_obj::lean_export("Lake.Module.linkInfoExportFacetConfig", module = "Lake.Build.Module")] module_link_info_export_facet_config / CONFIG_LINK_INFO_EXPORT: "linkInfoExport" = fetch_link_info_export().into_obj(), Obj::boxed(0), format_link_info_export_facet_config_lam_1().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.linkInfoNoExportFacetConfig", module = "Lake.Build.Module")] module_link_info_no_export_facet_config / CONFIG_LINK_INFO_NO_EXPORT: "linkInfoNoExport" = fetch_link_info_no_export().into_obj(), Obj::boxed(0), format_link_info_export_facet_config_lam_1().into_obj(), false, true;
    #[lean_obj::lean_export("Lake.Module.dynlibFacetConfig", module = "Lake.Build.Module")] module_dynlib_facet_config / CONFIG_DYNLIB: "dynlib" = fetch_rec_build_dynlib().into_obj(), g(&DATA_KIND_DYNLIB), format_q_dynlib_facet_config().into_obj(), true, true;
}

static MAP: LeanLazy<Obj> = LeanLazy::new(|| {
    let mut m = Obj::boxed(1);
    for (k, v) in [
        (&FACET_INPUT, &CONFIG_INPUT),
        (&FACET_LEAN, &CONFIG_LEAN),
        (&FACET_HEADER, &CONFIG_HEADER),
        (&FACET_IMPORTS, &CONFIG_IMPORTS),
        (&FACET_TRANS_IMPORTS, &CONFIG_TRANS_IMPORTS),
        (&FACET_PRECOMPILE_IMPORTS, &CONFIG_PRECOMPILE_IMPORTS),
        (&FACET_IMPORT_INFO, &CONFIG_IMPORT_INFO),
        (&FACET_ELAB_IMPORT_INFO, &CONFIG_ELAB_IMPORT_INFO),
        (&FACET_PRESETUP, &CONFIG_PRESETUP),
        (&FACET_SETUP, &CONFIG_SETUP),
        (&FACET_DEP_TRACE, &CONFIG_DEP_TRACE),
        (&FACET_DEP_HASH, &CONFIG_DEP_HASH),
        (&FACET_DEPS, &CONFIG_DEPS),
        (&FACET_LEAN_ARTS, &CONFIG_LEAN_ARTS),
        (&FACET_ELAB_ARTS, &CONFIG_ELAB_ARTS),
        (&FACET_IR_ARTS, &CONFIG_IR_ARTS),
        (&FACET_IMPORT_ARTS, &CONFIG_IMPORT_ARTS),
        (&FACET_IMPORT_ALL_ARTS, &CONFIG_IMPORT_ALL_ARTS),
        (&FACET_EXPORT_INFO, &CONFIG_EXPORT_INFO),
        (&FACET_IR_SIG_EXPORT_INFO, &CONFIG_IR_SIG_EXPORT_INFO),
        (&FACET_META_EXPORT_INFO, &CONFIG_META_EXPORT_INFO),
        (&FACET_LTAR, &CONFIG_LTAR),
        (&FACET_OLEAN, &CONFIG_OLEAN),
        (&FACET_OLEAN_SERVER, &CONFIG_OLEAN_SERVER),
        (&FACET_OLEAN_PRIVATE, &CONFIG_OLEAN_PRIVATE),
        (&FACET_ILEAN, &CONFIG_ILEAN),
        (&FACET_IR_SIG, &CONFIG_IR_SIG),
        (&FACET_IR, &CONFIG_IR),
        (&FACET_C, &CONFIG_C),
        (&FACET_BC, &CONFIG_BC),
        (&FACET_CO, &CONFIG_CO),
        (&FACET_CO_EXPORT, &CONFIG_CO_EXPORT),
        (&FACET_CO_NO_EXPORT, &CONFIG_CO_NO_EXPORT),
        (&FACET_BCO, &CONFIG_BCO),
        (&FACET_O, &CONFIG_O),
        (&FACET_O_EXPORT, &CONFIG_O_EXPORT),
        (&FACET_O_NO_EXPORT, &CONFIG_O_NO_EXPORT),
        (&FACET_LINK_INFO_EXPORT, &CONFIG_LINK_INFO_EXPORT),
        (&FACET_LINK_INFO_NO_EXPORT, &CONFIG_LINK_INFO_NO_EXPORT),
        (&FACET_DYNLIB, &CONFIG_DYNLIB),
    ] {
        m = insert(g(k), v.get().clone(), m);
    }

    for (k, v) in [
        (&FACET_ELAB_ARTS, &CONFIG_ELAB_ARTS),
        (&FACET_IR_ARTS, &CONFIG_IR_ARTS),
        (&FACET_META_EXPORT_INFO, &CONFIG_META_EXPORT_INFO),
    ] {
        m = insert(g(k), v.get().clone(), m);
    }

    m
});

/// `Lake.Module.initFacetConfigs`: the module's facets, in the source's order.
#[lean_obj::lean_export("Lake.Module.initFacetConfigs", module = "Lake.Build.Module")]
pub fn module_init_facet_configs() -> Obj {
    MAP.get().clone()
}

/// `Lake.initModuleFacetConfigs`: `Module.initFacetConfigs`.
#[lean_obj::lean_export("Lake.initModuleFacetConfigs", module = "Lake.Build.Module")]
pub fn init_module_facet_configs() -> Obj {
    MAP.get().clone()
}

/// The group's `DNameMap.insert`.
fn insert(k: Obj, v: Obj, t: Obj) -> Obj {
    crate::build::init_facets::dname_map_insert(k, v, t)
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn format_meta_export_info_facet_config_lam_0() -> Closure {
    {
        lean_obj::import! {
            pap fn p() -> Closure = "l_Lake_Module_metaExportInfoFacetConfig___lam__0___boxed" / 2;
        }
        p()
    }
}

fn format_elab_arts_facet_config_lam_0() -> Closure {
    {
        lean_obj::import! {
            pap fn p() -> Closure = "l_Lake_Module_elabArtsFacetConfig___lam__0___boxed" / 2;
        }
        p()
    }
}

fn format_q_lean_facet_config() -> Closure {
    super::format_query::file_path()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn format_q_header_facet_config() -> Closure {
    super::format_query::header()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn format_q_imports_facet_config() -> Closure {
    super::format_query::modules()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn format_q_import_arts_facet_config() -> Closure {
    super::format_query::import_arts()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn format_q_dep_hash_facet_config() -> Closure {
    super::format_query::hash()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn format_q_setup_facet_config() -> Closure {
    super::format_query::setup()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn format_q_dynlib_facet_config() -> Closure {
    super::format_query::dynlib()
}

// `importInfoFacetConfig` (v4.37): its fetch function is `_lam_2` over the job's data kind (the
// fetch under `ensureJob`), its format `_lam_0`.

lean_obj::import! {
    pap fn fetch_import_info(kind: Obj) -> Closure = "l_Lake_Module_importInfoFacetConfig___lam__2___boxed" / 9;
    pap fn fetch_elab_import_info(kind: Obj) -> Closure = "l_Lake_Module_elabImportInfoFacetConfig___lam__2___boxed" / 9;
    pap fn format_import_info_facet_config_lam_0() -> Closure = "l_Lake_Module_importInfoFacetConfig___lam__0___boxed" / 2;
}
configs! {
    #[lean_obj::lean_export("Lake.Module.importInfoFacetConfig", module = "Lake.Build.Module")] module_import_info_facet_config / CONFIG_IMPORT_INFO: "importInfo" = fetch_import_info(Obj::boxed(0)).into_obj(), Obj::boxed(0), format_import_info_facet_config_lam_0().into_obj(), true, true;
}
