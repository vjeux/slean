//! Port of Lake's `Lake.Build.Facets` facet names (`src/lake/Lake/Build/Facets.lean`, Copyright (c)
//! 2022 Mac Malone, Apache 2.0): each `builtin_facet` declares `<Namespace>.<facet>Facet : Name`,
//! the namespace's facet kind (`facetKindForNamespace`: `module`, `package`, `lean_lib`,
//! `lean_exe`, `extern_lib`, `input_file`, `input_dir`) followed by the facet's dotted name
//! (`builtin_facet oleanServerFacet @ olean.server : Module` is `module.olean.server`). The
//! facets' `FamilyDef FacetOut` instances have no code.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi};

fn name(parts: &[&str]) -> Obj {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
        .into_obj()
}

macro_rules! facets {
    ($($(#[$f_lean:meta])* $f:ident = [$($p:literal),+];)*) => {
        $(
            #[doc = concat!("The facet name `", $($p, " ",)+ "` (its components).")]
            $(#[$f_lean])* pub fn $f() -> Obj {
                static G: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| name(&[$($p),+]));
                G.get().clone()
            }
        )*
    };
}

facets! {
    #[lean_obj::lean_export("Lake.Module.leanFacet")] module_lean_facet = ["module", "lean"];
    #[lean_obj::lean_export("Lake.Module.headerFacet")] module_header_facet = ["module", "header"];
    #[lean_obj::lean_export("Lake.Module.setupFacet")] module_setup_facet = ["module", "setup"];
    #[lean_obj::lean_export("Lake.Module.depTraceFacet")] module_dep_trace_facet = ["module", "depTrace"];
    #[lean_obj::lean_export("Lake.Module.depHashFacet")] module_dep_hash_facet = ["module", "depHash"];
    #[lean_obj::lean_export("Lake.Module.depsFacet")] module_deps_facet = ["module", "deps"];
    #[lean_obj::lean_export("Lake.Module.importInfoFacet")] module_import_info_facet = ["module", "importInfo"];
    #[lean_obj::lean_export("Lake.Module.exportInfoFacet")] module_export_info_facet = ["module", "exportInfo"];
    #[lean_obj::lean_export("Lake.Module.metaExportInfoFacet")] module_meta_export_info_facet = ["module", "metaExportInfo"];
    #[lean_obj::lean_export("Lake.Module.importArtsFacet")] module_import_arts_facet = ["module", "importArts"];
    #[lean_obj::lean_export("Lake.Module.importAllArtsFacet")] module_import_all_arts_facet = ["module", "importAllArts"];
    #[lean_obj::lean_export("Lake.Module.leanArtsFacet")] module_lean_arts_facet = ["module", "leanArts"];
    #[lean_obj::lean_export("Lake.Module.elabArtsFacet")] module_elab_arts_facet = ["module", "elabArts"];
    #[lean_obj::lean_export("Lake.Module.irArtsFacet")] module_ir_arts_facet = ["module", "irArts"];
    #[lean_obj::lean_export("Lake.Module.ltarFacet")] module_ltar_facet = ["module", "ltar"];
    #[lean_obj::lean_export("Lake.Module.oleanFacet")] module_olean_facet = ["module", "olean"];
    #[lean_obj::lean_export("Lake.Module.oleanServerFacet")] module_olean_server_facet = ["module", "olean", "server"];
    #[lean_obj::lean_export("Lake.Module.oleanPrivateFacet")] module_olean_private_facet = ["module", "olean", "private"];
    #[lean_obj::lean_export("Lake.Module.ileanFacet")] module_ilean_facet = ["module", "ilean"];
    #[lean_obj::lean_export("Lake.Module.irSigFacet")] module_ir_sig_facet = ["module", "ir", "sig"];
    #[lean_obj::lean_export("Lake.Module.irFacet")] module_ir_facet = ["module", "ir"];
    #[lean_obj::lean_export("Lake.Module.cFacet")] module_c_facet = ["module", "c"];
    #[lean_obj::lean_export("Lake.Module.bcFacet")] module_bc_facet = ["module", "bc"];
    #[lean_obj::lean_export("Lake.Module.coFacet")] module_co_facet = ["module", "c", "o"];
    #[lean_obj::lean_export("Lake.Module.coExportFacet")] module_co_export_facet = ["module", "c", "o", "export"];
    #[lean_obj::lean_export("Lake.Module.coNoExportFacet")] module_co_no_export_facet = ["module", "c", "o", "noexport"];
    #[lean_obj::lean_export("Lake.Module.bcoFacet")] module_bco_facet = ["module", "bc", "o"];
    #[lean_obj::lean_export("Lake.Module.oFacet")] module_o_facet = ["module", "o"];
    #[lean_obj::lean_export("Lake.Module.oExportFacet")] module_o_export_facet = ["module", "o", "export"];
    #[lean_obj::lean_export("Lake.Module.oNoExportFacet")] module_o_no_export_facet = ["module", "o", "noexport"];
    #[lean_obj::lean_export("Lake.Module.linkInfoExportFacet")] module_link_info_export_facet = ["module", "linkInfoExport"];
    #[lean_obj::lean_export("Lake.Module.linkInfoNoExportFacet")] module_link_info_no_export_facet = ["module", "linkInfoNoExport"];
    #[lean_obj::lean_export("Lake.Package.optBuildCacheFacet")] package_opt_build_cache_facet = ["package", "optCache"];
    #[lean_obj::lean_export("Lake.Package.buildCacheFacet")] package_build_cache_facet = ["package", "cache"];
    #[lean_obj::lean_export("Lake.Package.optReservoirBarrelFacet")] package_opt_reservoir_barrel_facet = ["package", "optBarrel"];
    #[lean_obj::lean_export("Lake.Package.reservoirBarrelFacet")] package_reservoir_barrel_facet = ["package", "barrel"];
    #[lean_obj::lean_export("Lake.Package.optGitHubReleaseFacet")] package_opt_git_hub_release_facet = ["package", "optRelease"];
    #[lean_obj::lean_export("Lake.Package.gitHubReleaseFacet")] package_git_hub_release_facet = ["package", "release"];
    #[lean_obj::lean_export("Lake.Package.extraDepFacet")] package_extra_dep_facet = ["package", "extraDep"];
    #[lean_obj::lean_export("Lake.LeanLib.defaultFacet")] lean_lib_default_facet = ["lean_lib", "default"];
    #[lean_obj::lean_export("Lake.LeanLib.elabArtsFacet")] lean_lib_elab_arts_facet = ["lean_lib", "elabArts"];
    #[lean_obj::lean_export("Lake.LeanLib.irArtsFacet")] lean_lib_ir_arts_facet = ["lean_lib", "irArts"];
    #[lean_obj::lean_export("Lake.LeanLib.leanArtsFacet")] lean_lib_lean_arts_facet = ["lean_lib", "leanArts"];
    #[lean_obj::lean_export("Lake.LeanLib.staticFacet")] lean_lib_static_facet = ["lean_lib", "static"];
    #[lean_obj::lean_export("Lake.LeanLib.staticExportFacet")] lean_lib_static_export_facet = ["lean_lib", "static", "export"];
    #[lean_obj::lean_export("Lake.LeanLib.sharedFacet")] lean_lib_shared_facet = ["lean_lib", "shared"];
    #[lean_obj::lean_export("Lake.LeanLib.extraDepFacet")] lean_lib_extra_dep_facet = ["lean_lib", "extraDep"];
    #[lean_obj::lean_export("Lake.LeanExe.defaultFacet")] lean_exe_default_facet = ["lean_exe", "default"];
    #[lean_obj::lean_export("Lake.LeanExe.exeFacet")] lean_exe_exe_facet = ["lean_exe", "exe"];
    #[lean_obj::lean_export("Lake.ExternLib.defaultFacet")] extern_lib_default_facet = ["extern_lib", "default"];
    #[lean_obj::lean_export("Lake.ExternLib.staticFacet")] extern_lib_static_facet = ["extern_lib", "static"];
    #[lean_obj::lean_export("Lake.ExternLib.sharedFacet")] extern_lib_shared_facet = ["extern_lib", "shared"];
    #[lean_obj::lean_export("Lake.ExternLib.dynlibFacet")] extern_lib_dynlib_facet = ["extern_lib", "dynlib"];
    #[lean_obj::lean_export("Lake.InputFile.defaultFacet")] input_file_default_facet = ["input_file", "default"];
    #[lean_obj::lean_export("Lake.InputDir.defaultFacet")] input_dir_default_facet = ["input_dir", "default"];
}
