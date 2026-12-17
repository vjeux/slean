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
    ($($f:ident = [$($p:literal),+];)*) => {
        $(
            #[doc = concat!("The facet name `", $($p, " ",)+ "` (its components).")]
            pub fn $f() -> Obj {
                static G: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| name(&[$($p),+]));
                G.get().clone()
            }
        )*
    };
}

facets! {
    module_lean_facet = ["module", "lean"];
    module_header_facet = ["module", "header"];
    module_setup_facet = ["module", "setup"];
    module_dep_trace_facet = ["module", "depTrace"];
    module_dep_hash_facet = ["module", "depHash"];
    module_deps_facet = ["module", "deps"];
    module_import_info_facet = ["module", "importInfo"];
    module_export_info_facet = ["module", "exportInfo"];
    module_meta_export_info_facet = ["module", "metaExportInfo"];
    module_import_arts_facet = ["module", "importArts"];
    module_import_all_arts_facet = ["module", "importAllArts"];
    module_lean_arts_facet = ["module", "leanArts"];
    module_elab_arts_facet = ["module", "elabArts"];
    module_ir_arts_facet = ["module", "irArts"];
    module_ltar_facet = ["module", "ltar"];
    module_olean_facet = ["module", "olean"];
    module_olean_server_facet = ["module", "olean", "server"];
    module_olean_private_facet = ["module", "olean", "private"];
    module_ilean_facet = ["module", "ilean"];
    module_ir_sig_facet = ["module", "ir", "sig"];
    module_ir_facet = ["module", "ir"];
    module_c_facet = ["module", "c"];
    module_bc_facet = ["module", "bc"];
    module_co_facet = ["module", "c", "o"];
    module_co_export_facet = ["module", "c", "o", "export"];
    module_co_no_export_facet = ["module", "c", "o", "noexport"];
    module_bco_facet = ["module", "bc", "o"];
    module_o_facet = ["module", "o"];
    module_o_export_facet = ["module", "o", "export"];
    module_o_no_export_facet = ["module", "o", "noexport"];
    module_link_info_export_facet = ["module", "linkInfoExport"];
    module_link_info_no_export_facet = ["module", "linkInfoNoExport"];
    package_opt_build_cache_facet = ["package", "optCache"];
    package_build_cache_facet = ["package", "cache"];
    package_opt_reservoir_barrel_facet = ["package", "optBarrel"];
    package_reservoir_barrel_facet = ["package", "barrel"];
    package_opt_git_hub_release_facet = ["package", "optRelease"];
    package_git_hub_release_facet = ["package", "release"];
    package_extra_dep_facet = ["package", "extraDep"];
    lean_lib_default_facet = ["lean_lib", "default"];
    lean_lib_elab_arts_facet = ["lean_lib", "elabArts"];
    lean_lib_ir_arts_facet = ["lean_lib", "irArts"];
    lean_lib_lean_arts_facet = ["lean_lib", "leanArts"];
    lean_lib_static_facet = ["lean_lib", "static"];
    lean_lib_static_export_facet = ["lean_lib", "static", "export"];
    lean_lib_shared_facet = ["lean_lib", "shared"];
    lean_lib_extra_dep_facet = ["lean_lib", "extraDep"];
    lean_exe_default_facet = ["lean_exe", "default"];
    lean_exe_exe_facet = ["lean_exe", "exe"];
    extern_lib_default_facet = ["extern_lib", "default"];
    extern_lib_static_facet = ["extern_lib", "static"];
    extern_lib_shared_facet = ["extern_lib", "shared"];
    extern_lib_dynlib_facet = ["extern_lib", "dynlib"];
    input_file_default_facet = ["input_file", "default"];
    input_dir_default_facet = ["input_dir", "default"];
}
