//! Port of Lake's `Lake.Build.Infos` (`src/lake/Lake/Build/Infos.lean`): the build infos of the
//! builtin facets (`BuildInfo.facet key kind target facet`). The facet and data kind names are the
//! original's globals (Lake.Build.Facets, Lake.Build.Infos); the private ones and the rest of the
//! module are the original's. Lake code is not under a heartbeat budget.
//!
//! A `Module` holds its library (field 0) and name (1), a library or other configuration target
//! its package (0) and name (1), and a `Package` its key name (2). `BuildInfo.facet` is
//! constructor 1 of four fields; `BuildKey`: 1 `package`, 2 `packageModule`, 3 `packageTarget`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi};

lean_obj::global! {
    pub static MODULE_KEYWORD: Name = "l_Lake_Module_keyword";
    pub static PACKAGE_KEYWORD: Name = "l_Lake_Package_keyword";
    pub static LEAN_EXE_KEYWORD: Name = "l_Lake_LeanExe_keyword";
    pub static EXTERN_LIB_KEYWORD: Name = "l_Lake_ExternLib_keyword";
    pub static INPUT_FILE_KEYWORD: Name = "l_Lake_InputFile_keyword";
    pub static INPUT_DIR_KEYWORD: Name = "l_Lake_InputDir_keyword";
    pub static EXTERN_LIB_DYNLIB: Name = "l_Lake_ExternLib_dynlibFacet";
    pub static EXTERN_LIB_SHARED: Name = "l_Lake_ExternLib_sharedFacet";
    pub static EXTERN_LIB_STATIC: Name = "l_Lake_ExternLib_staticFacet";
    pub static INPUT_DIR_DEFAULT: Name = "l_Lake_InputDir_defaultFacet";
    pub static INPUT_FILE_DEFAULT: Name = "l_Lake_InputFile_defaultFacet";
    pub static LEAN_EXE_EXE: Name = "l_Lake_LeanExe_exeFacet";
    pub static LEAN_LIB_DEFAULT: Name = "l_Lake_LeanLib_defaultFacet";
    pub static LEAN_LIB_EXTRA_DEP: Name = "l_Lake_LeanLib_extraDepFacet";
    pub static LEAN_LIB_LEAN_ARTS: Name = "l_Lake_LeanLib_leanArtsFacet";
    pub static LEAN_LIB_SHARED: Name = "l_Lake_LeanLib_sharedFacet";
    pub static LEAN_LIB_STATIC_EXPORT: Name = "l_Lake_LeanLib_staticExportFacet";
    pub static LEAN_LIB_STATIC: Name = "l_Lake_LeanLib_staticFacet";
    pub static MODULE_BC: Name = "l_Lake_Module_bcFacet";
    pub static MODULE_BCO: Name = "l_Lake_Module_bcoFacet";
    pub static MODULE_C: Name = "l_Lake_Module_cFacet";
    pub static MODULE_CO_EXPORT: Name = "l_Lake_Module_coExportFacet";
    pub static MODULE_CO: Name = "l_Lake_Module_coFacet";
    pub static MODULE_CO_NO_EXPORT: Name = "l_Lake_Module_coNoExportFacet";
    pub static MODULE_DEP_HASH: Name = "l_Lake_Module_depHashFacet";
    pub static MODULE_DEPS: Name = "l_Lake_Module_depsFacet";
    pub static MODULE_DEP_TRACE: Name = "l_Lake_Module_depTraceFacet";
    pub static MODULE_EXPORT_INFO: Name = "l_Lake_Module_exportInfoFacet";
    pub static MODULE_HEADER: Name = "l_Lake_Module_headerFacet";
    pub static MODULE_ILEAN: Name = "l_Lake_Module_ileanFacet";
    pub static MODULE_IMPORT_ALL_ARTS: Name = "l_Lake_Module_importAllArtsFacet";
    pub static MODULE_IMPORT_ARTS: Name = "l_Lake_Module_importArtsFacet";
    pub static MODULE_IMPORT_INFO: Name = "l_Lake_Module_importInfoFacet";
    pub static MODULE_IR: Name = "l_Lake_Module_irFacet";
    pub static MODULE_IR_SIG: Name = "l_Lake_Module_irSigFacet";
    pub static MODULE_LEAN_ARTS: Name = "l_Lake_Module_leanArtsFacet";
    pub static MODULE_LEAN: Name = "l_Lake_Module_leanFacet";
    pub static MODULE_LINK_INFO_EXPORT: Name = "l_Lake_Module_linkInfoExportFacet";
    pub static MODULE_LINK_INFO_NO_EXPORT: Name = "l_Lake_Module_linkInfoNoExportFacet";
    pub static MODULE_LTAR: Name = "l_Lake_Module_ltarFacet";
    pub static MODULE_O_EXPORT: Name = "l_Lake_Module_oExportFacet";
    pub static MODULE_OLEAN: Name = "l_Lake_Module_oleanFacet";
    pub static MODULE_OLEAN_PRIVATE: Name = "l_Lake_Module_oleanPrivateFacet";
    pub static MODULE_OLEAN_SERVER: Name = "l_Lake_Module_oleanServerFacet";
    pub static MODULE_O: Name = "l_Lake_Module_oFacet";
    pub static MODULE_O_NO_EXPORT: Name = "l_Lake_Module_oNoExportFacet";
    pub static MODULE_SETUP: Name = "l_Lake_Module_setupFacet";
    pub static PACKAGE_BUILD_CACHE: Name = "l_Lake_Package_buildCacheFacet";
}

lean_obj::global! {
    pub static LEAN_LIB_ELAB_ARTS: Name = "l_Lake_LeanLib_elabArtsFacet";
    pub static LEAN_LIB_IR_ARTS: Name = "l_Lake_LeanLib_irArtsFacet";
    pub static MODULE_ELAB_ARTS: Name = "l_Lake_Module_elabArtsFacet";
    pub static MODULE_IR_ARTS: Name = "l_Lake_Module_irArtsFacet";
    pub static MODULE_META_EXPORT_INFO: Name = "l_Lake_Module_metaExportInfoFacet";
}

lean_obj::global! {
    pub static PACKAGE_ARTIFACT_CACHE: Name = "l_Lake_Package_artifactCacheFacet";
    pub static PACKAGE_EXTRA_DEP: Name = "l_Lake_Package_extraDepFacet";
    pub static PACKAGE_GIT_HUB_RELEASE: Name = "l_Lake_Package_gitHubReleaseFacet";
    pub static PACKAGE_OPT_ARTIFACT_CACHE: Name = "l_Lake_Package_optArtifactCacheFacet";
    pub static PACKAGE_OPT_BUILD_CACHE: Name = "l_Lake_Package_optBuildCacheFacet";
    pub static PACKAGE_OPT_GIT_HUB_RELEASE: Name = "l_Lake_Package_optGitHubReleaseFacet";
    pub static PACKAGE_OPT_RESERVOIR_BARREL: Name = "l_Lake_Package_optReservoirBarrelFacet";
    pub static PACKAGE_RESERVOIR_BARREL: Name = "l_Lake_Package_reservoirBarrelFacet";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `BuildInfo.facet key kind target facet`.
fn info(key: Obj, kind: Name, target: Obj, facet: &Name) -> Obj {
    Obj::new_ctor(
        1,
        [key, kind.into_obj(), target, facet.clone().into_obj()],
        0,
    )
    .finish()
}

/// A module's key: `.packageModule pkg.keyName name`.
fn module_key(m: &Obj) -> Obj {
    let pkg = field(field(m, 0), 0);
    Obj::new_ctor(2, [field(pkg, 2).clone(), field(m, 1).clone()], 0).finish()
}

/// A configuration target's key: `.packageTarget pkg.keyName name`.
fn target_key(t: &Obj) -> Obj {
    Obj::new_ctor(3, [field(field(t, 0), 2).clone(), field(t, 1).clone()], 0).finish()
}

/// A package's key: `.package keyName`.
fn package_key(p: &Obj) -> Obj {
    Obj::new_ctor(1, [field(p, 2).clone()], 0).finish()
}

/// `LeanLib`'s data kind, `lean_lib` (a private constant in the compiled code).
fn lean_lib_kind() -> Name {
    Name::str(Name::anonymous(), LString::new("lean_lib"))
}

macro_rules! facet_infos {
    ($key:ident, $kind:expr; $($(#[$fname_lean:meta])* $fname:ident => $facet:ident),* $(,)?) => {
        $(
            #[doc = concat!("The `", stringify!($facet), "` facet's build info.")]
            $(#[$fname_lean])* pub fn $fname(t: Obj) -> Obj {
                let key = $key(&t);
                info(key, $kind, t, $facet.get())
            }
        )*
    };
}

facet_infos!(module_key, MODULE_KEYWORD.get().clone();
    #[lean_obj::lean_export("Lake.Module.bc")] module_bc => MODULE_BC, #[lean_obj::lean_export("Lake.Module.bco")] module_bco => MODULE_BCO, #[lean_obj::lean_export("Lake.Module.c")] module_c => MODULE_C,
    #[lean_obj::lean_export("Lake.Module.coExport")] module_co_export => MODULE_CO_EXPORT, #[lean_obj::lean_export("Lake.Module.co")] module_co => MODULE_CO,
    #[lean_obj::lean_export("Lake.Module.coNoExport")] module_co_no_export => MODULE_CO_NO_EXPORT, #[lean_obj::lean_export("Lake.Module.depHash")] module_dep_hash => MODULE_DEP_HASH,
    #[lean_obj::lean_export("Lake.Module.deps")] module_deps => MODULE_DEPS, #[lean_obj::lean_export("Lake.Module.depTrace")] module_dep_trace => MODULE_DEP_TRACE,
    #[lean_obj::lean_export("Lake.Module.elabArts")] module_elab_arts => MODULE_ELAB_ARTS, #[lean_obj::lean_export("Lake.Module.exportInfo")] module_export_info => MODULE_EXPORT_INFO,
    #[lean_obj::lean_export("Lake.Module.header")] module_header => MODULE_HEADER, #[lean_obj::lean_export("Lake.Module.ilean")] module_ilean => MODULE_ILEAN,
    #[lean_obj::lean_export("Lake.Module.importAllArts")] module_import_all_arts => MODULE_IMPORT_ALL_ARTS, #[lean_obj::lean_export("Lake.Module.importArts")] module_import_arts => MODULE_IMPORT_ARTS,
    #[lean_obj::lean_export("Lake.Module.importInfo")] module_import_info => MODULE_IMPORT_INFO, #[lean_obj::lean_export("Lake.Module.irArts")] module_ir_arts => MODULE_IR_ARTS,
    #[lean_obj::lean_export("Lake.Module.ir")] module_ir => MODULE_IR, #[lean_obj::lean_export("Lake.Module.irSig")] module_ir_sig => MODULE_IR_SIG, #[lean_obj::lean_export("Lake.Module.leanArts")] module_lean_arts => MODULE_LEAN_ARTS,
    #[lean_obj::lean_export("Lake.Module.lean")] module_lean => MODULE_LEAN, #[lean_obj::lean_export("Lake.Module.linkInfoExport")] module_link_info_export => MODULE_LINK_INFO_EXPORT,
    #[lean_obj::lean_export("Lake.Module.linkInfoNoExport")] module_link_info_no_export => MODULE_LINK_INFO_NO_EXPORT, #[lean_obj::lean_export("Lake.Module.ltar")] module_ltar => MODULE_LTAR,
    #[lean_obj::lean_export("Lake.Module.metaExportInfo")] module_meta_export_info => MODULE_META_EXPORT_INFO, #[lean_obj::lean_export("Lake.Module.oExport")] module_o_export => MODULE_O_EXPORT,
    #[lean_obj::lean_export("Lake.Module.olean")] module_olean => MODULE_OLEAN, #[lean_obj::lean_export("Lake.Module.oleanPrivate")] module_olean_private => MODULE_OLEAN_PRIVATE,
    #[lean_obj::lean_export("Lake.Module.oleanServer")] module_olean_server => MODULE_OLEAN_SERVER, #[lean_obj::lean_export("Lake.Module.o")] module_o => MODULE_O,
    #[lean_obj::lean_export("Lake.Module.oNoExport")] module_o_no_export => MODULE_O_NO_EXPORT, #[lean_obj::lean_export("Lake.Module.setup")] module_setup => MODULE_SETUP,
);

facet_infos!(package_key, PACKAGE_KEYWORD.get().clone();
    #[lean_obj::lean_export("Lake.Package.artifactCache")] package_artifact_cache => PACKAGE_ARTIFACT_CACHE,
    #[lean_obj::lean_export("Lake.Package.buildCache")] package_build_cache => PACKAGE_BUILD_CACHE, #[lean_obj::lean_export("Lake.Package.extraDep")] package_extra_dep => PACKAGE_EXTRA_DEP,
    #[lean_obj::lean_export("Lake.Package.optArtifactCache")] package_opt_artifact_cache => PACKAGE_OPT_ARTIFACT_CACHE,
    #[lean_obj::lean_export("Lake.Package.gitHubRelease")] package_git_hub_release => PACKAGE_GIT_HUB_RELEASE,
    #[lean_obj::lean_export("Lake.Package.optBuildCache")] package_opt_build_cache => PACKAGE_OPT_BUILD_CACHE,
    #[lean_obj::lean_export("Lake.Package.optGitHubRelease")] package_opt_git_hub_release => PACKAGE_OPT_GIT_HUB_RELEASE,
    #[lean_obj::lean_export("Lake.Package.optReservoirBarrel")] package_opt_reservoir_barrel => PACKAGE_OPT_RESERVOIR_BARREL,
    #[lean_obj::lean_export("Lake.Package.reservoirBarrel")] package_reservoir_barrel => PACKAGE_RESERVOIR_BARREL,
);

facet_infos!(target_key, lean_lib_kind();
    #[lean_obj::lean_export("Lake.LeanLib.default")] lean_lib_default => LEAN_LIB_DEFAULT, #[lean_obj::lean_export("Lake.LeanLib.elabArts")] lean_lib_elab_arts => LEAN_LIB_ELAB_ARTS,
    #[lean_obj::lean_export("Lake.LeanLib.extraDep")] lean_lib_extra_dep => LEAN_LIB_EXTRA_DEP, #[lean_obj::lean_export("Lake.LeanLib.irArts")] lean_lib_ir_arts => LEAN_LIB_IR_ARTS,
    #[lean_obj::lean_export("Lake.LeanLib.leanArts")] lean_lib_lean_arts => LEAN_LIB_LEAN_ARTS, #[lean_obj::lean_export("Lake.LeanLib.shared")] lean_lib_shared => LEAN_LIB_SHARED,
    #[lean_obj::lean_export("Lake.LeanLib.staticExport")] lean_lib_static_export => LEAN_LIB_STATIC_EXPORT, #[lean_obj::lean_export("Lake.LeanLib.static")] lean_lib_static => LEAN_LIB_STATIC,
);

facet_infos!(target_key, LEAN_EXE_KEYWORD.get().clone(); #[lean_obj::lean_export("Lake.LeanExe.exe")] lean_exe_exe => LEAN_EXE_EXE);

facet_infos!(target_key, EXTERN_LIB_KEYWORD.get().clone();
    #[lean_obj::lean_export("Lake.ExternLib.dynlib")] extern_lib_dynlib => EXTERN_LIB_DYNLIB, #[lean_obj::lean_export("Lake.ExternLib.shared")] extern_lib_shared => EXTERN_LIB_SHARED,
    #[lean_obj::lean_export("Lake.ExternLib.static")] extern_lib_static => EXTERN_LIB_STATIC,
);

facet_infos!(target_key, INPUT_FILE_KEYWORD.get().clone(); #[lean_obj::lean_export("Lake.InputFile.default")] input_file_default => INPUT_FILE_DEFAULT);

facet_infos!(target_key, INPUT_DIR_KEYWORD.get().clone(); #[lean_obj::lean_export("Lake.InputDir.default")] input_dir_default => INPUT_DIR_DEFAULT);

// ----- The facets of the internal module, library and package facets, the generic facet infos
// and the build keys.

lean_obj::global! {
    pub static MODULE_INPUT: Name = "l_Lake_Module_inputFacet";
    pub static MODULE_IMPORTS: Name = "l_Lake_Module_importsFacet";
    pub static MODULE_TRANS_IMPORTS: Name = "l_Lake_Module_transImportsFacet";
    pub static MODULE_PRECOMPILE_IMPORTS: Name = "l_Lake_Module_precompileImportsFacet";
    pub static MODULE_PRESETUP: Name = "l_Lake_Module_presetupFacet";
    pub static MODULE_DYNLIB: Name = "l_Lake_Module_dynlibFacet";
    pub static LEAN_LIB_MODULES: Name = "l_Lake_LeanLib_modulesFacet";
    pub static PACKAGE_DEPS: Name = "l_Lake_Package_depsFacet";
    pub static PACKAGE_TRANS_DEPS: Name = "l_Lake_Package_transDepsFacet";
    pub static PACKAGE_DEFAULT_MODULES: Name = "l_Lake_Package_defaultModulesFacet";
}

facet_infos!(module_key, MODULE_KEYWORD.get().clone();
    #[lean_obj::lean_export("Lake.Module.input")] input => MODULE_INPUT, #[lean_obj::lean_export("Lake.Module.imports")] imports => MODULE_IMPORTS, #[lean_obj::lean_export("Lake.Module.transImports")] trans_imports => MODULE_TRANS_IMPORTS,
    #[lean_obj::lean_export("Lake.Module.precompileImports")] precompile_imports => MODULE_PRECOMPILE_IMPORTS, #[lean_obj::lean_export("Lake.Module.presetup")] presetup => MODULE_PRESETUP,
    #[lean_obj::lean_export("Lake.Module.dynlib")] module_dynlib => MODULE_DYNLIB,
);

facet_infos!(target_key, lean_lib_kind(); #[lean_obj::lean_export("Lake.LeanLib.modules")] modules => LEAN_LIB_MODULES);

facet_infos!(package_key, PACKAGE_KEYWORD.get().clone();
    #[lean_obj::lean_export("Lake.Package.deps")] package_deps => PACKAGE_DEPS, #[lean_obj::lean_export("Lake.Package.transDeps")] trans_deps => PACKAGE_TRANS_DEPS,
    #[lean_obj::lean_export("Lake.Package.defaultModules")] default_modules => PACKAGE_DEFAULT_MODULES,
);

/// `Lake.Module.key`: `.packageModule pkg.keyName name`.
#[lean_obj::lean_export("Lake.Module.key")]
pub fn module_key_port(m: Obj) -> Obj {
    module_key(&m)
}

/// `Lake.ConfigTarget.key`: `.packageTarget pkg.keyName name`.
#[lean_obj::lean_export("Lake.ConfigTarget.key", boxed)]
pub fn config_target_key(_kind: &Name, t: &Obj) -> Obj {
    target_key(t)
}

/// `BuildKey.facet target facet` (constructor 4).
fn facet_key(target: Obj, facet: &Name) -> Obj {
    Obj::new_ctor(4, [target, facet.clone().into_obj()], 0).finish()
}

/// `Lake.LeanExe.exeBuildKey`.
#[lean_obj::lean_export("Lake.LeanExe.exeBuildKey", boxed)]
pub fn exe_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), LEAN_EXE_EXE.get())
}

/// `Lake.ExternLib.staticBuildKey`.
#[lean_obj::lean_export("Lake.ExternLib.staticBuildKey", boxed)]
pub fn static_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), EXTERN_LIB_STATIC.get())
}

/// `Lake.ExternLib.sharedBuildKey`.
#[lean_obj::lean_export("Lake.ExternLib.sharedBuildKey", boxed)]
pub fn shared_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), EXTERN_LIB_SHARED.get())
}

/// `Lake.ExternLib.dynlibBuildKey`.
#[lean_obj::lean_export("Lake.ExternLib.dynlibBuildKey", boxed)]
pub fn dynlib_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), EXTERN_LIB_DYNLIB.get())
}

/// `Lake.Module.facetCore facet self`.
#[lean_obj::lean_export("Lake.Module.facetCore")]
pub fn module_facet_core(facet: Name, m: Obj) -> Obj {
    let key = module_key(&m);
    info(key, MODULE_KEYWORD.get().clone(), m, &facet)
}

/// `kind ++ facet`.
fn qualified(kind: &Name, facet: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(kind.clone(), facet)
}

/// `Lake.Module.facet facet self`: the facet qualified by `module`.
#[lean_obj::lean_export("Lake.Module.facet")]
pub fn module_facet(facet: Name, m: Obj) -> Obj {
    module_facet_core(qualified(MODULE_KEYWORD.get(), facet), m)
}

/// `Lake.Package.target target self`: `BuildInfo.target` (constructor 0).
#[lean_obj::lean_export("Lake.Package.target")]
pub fn target(t: Name, pkg: Obj) -> Obj {
    Obj::new_ctor(0, [pkg, t.into_obj()], 0).finish()
}

/// `Lake.Package.facetCore facet self`.
#[lean_obj::lean_export("Lake.Package.facetCore")]
pub fn package_facet_core(facet: Name, pkg: Obj) -> Obj {
    let key = package_key(&pkg);
    info(key, PACKAGE_KEYWORD.get().clone(), pkg, &facet)
}

/// `Lake.Package.facet facet self`.
#[lean_obj::lean_export("Lake.Package.facet")]
pub fn package_facet(facet: Name, pkg: Obj) -> Obj {
    package_facet_core(qualified(PACKAGE_KEYWORD.get(), facet), pkg)
}

fn target_facet_core(kind: Name, facet: Name, t: Obj) -> Obj {
    let key = target_key(&t);
    info(key, kind, t, &facet)
}

/// `Lake.LeanLib.facetCore facet self`.
#[lean_obj::lean_export("Lake.LeanLib.facetCore")]
pub fn lean_lib_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(lean_lib_kind(), facet, t)
}

/// `Lake.LeanLib.facet facet self`.
#[lean_obj::lean_export("Lake.LeanLib.facet")]
pub fn lean_lib_facet(facet: Name, t: Obj) -> Obj {
    lean_lib_facet_core(qualified(&lean_lib_kind(), facet), t)
}

/// `Lake.LeanExe.facetCore facet self`.
#[lean_obj::lean_export("Lake.LeanExe.facetCore")]
pub fn lean_exe_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(LEAN_EXE_KEYWORD.get().clone(), facet, t)
}

/// `Lake.ExternLib.facetCore facet self`.
#[lean_obj::lean_export("Lake.ExternLib.facetCore")]
pub fn extern_lib_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(EXTERN_LIB_KEYWORD.get().clone(), facet, t)
}

/// `Lake.InputFile.facetCore facet self`.
#[lean_obj::lean_export("Lake.InputFile.facetCore")]
pub fn input_file_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(INPUT_FILE_KEYWORD.get().clone(), facet, t)
}

/// `Lake.InputDir.facetCore facet self`.
#[lean_obj::lean_export("Lake.InputDir.facetCore")]
pub fn input_dir_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(INPUT_DIR_KEYWORD.get().clone(), facet, t)
}
