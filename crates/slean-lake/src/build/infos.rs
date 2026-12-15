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

slean_version::if_ge_4_36! {
    lean_obj::global! {
        pub static LEAN_LIB_ELAB_ARTS: Name = "l_Lake_LeanLib_elabArtsFacet";
        pub static LEAN_LIB_IR_ARTS: Name = "l_Lake_LeanLib_irArtsFacet";
        pub static MODULE_ELAB_ARTS: Name = "l_Lake_Module_elabArtsFacet";
        pub static MODULE_IR_ARTS: Name = "l_Lake_Module_irArtsFacet";
        pub static MODULE_META_EXPORT_INFO: Name = "l_Lake_Module_metaExportInfoFacet";
    }
}
slean_version::if_lt_4_36! {
    lean_obj::global! {
        pub static LEAN_LIB_ELAB_ARTS: Name = "l_Lake_LeanLib_leanArtsFacet";
        pub static LEAN_LIB_IR_ARTS: Name = "l_Lake_LeanLib_leanArtsFacet";
        pub static MODULE_ELAB_ARTS: Name = "l_Lake_Module_leanArtsFacet";
        pub static MODULE_IR_ARTS: Name = "l_Lake_Module_leanArtsFacet";
        pub static MODULE_META_EXPORT_INFO: Name = "l_Lake_Module_exportInfoFacet";
    }
}

lean_obj::global! {
    pub static PACKAGE_EXTRA_DEP: Name = "l_Lake_Package_extraDepFacet";
    pub static PACKAGE_GIT_HUB_RELEASE: Name = "l_Lake_Package_gitHubReleaseFacet";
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
    ($key:ident, $kind:expr; $($fname:ident => $facet:ident),* $(,)?) => {
        $(
            #[doc = concat!("The `", stringify!($facet), "` facet's build info.")]
            pub fn $fname(t: Obj) -> Obj {
                let key = $key(&t);
                info(key, $kind, t, $facet.get())
            }
        )*
    };
}

facet_infos!(module_key, MODULE_KEYWORD.get().clone();
    module_bc => MODULE_BC, module_bco => MODULE_BCO, module_c => MODULE_C,
    module_co_export => MODULE_CO_EXPORT, module_co => MODULE_CO,
    module_co_no_export => MODULE_CO_NO_EXPORT, module_dep_hash => MODULE_DEP_HASH,
    module_deps => MODULE_DEPS, module_dep_trace => MODULE_DEP_TRACE,
    module_elab_arts => MODULE_ELAB_ARTS, module_export_info => MODULE_EXPORT_INFO,
    module_header => MODULE_HEADER, module_ilean => MODULE_ILEAN,
    module_import_all_arts => MODULE_IMPORT_ALL_ARTS, module_import_arts => MODULE_IMPORT_ARTS,
    module_import_info => MODULE_IMPORT_INFO, module_ir_arts => MODULE_IR_ARTS,
    module_ir => MODULE_IR, module_ir_sig => MODULE_IR_SIG, module_lean_arts => MODULE_LEAN_ARTS,
    module_lean => MODULE_LEAN, module_link_info_export => MODULE_LINK_INFO_EXPORT,
    module_link_info_no_export => MODULE_LINK_INFO_NO_EXPORT, module_ltar => MODULE_LTAR,
    module_meta_export_info => MODULE_META_EXPORT_INFO, module_o_export => MODULE_O_EXPORT,
    module_olean => MODULE_OLEAN, module_olean_private => MODULE_OLEAN_PRIVATE,
    module_olean_server => MODULE_OLEAN_SERVER, module_o => MODULE_O,
    module_o_no_export => MODULE_O_NO_EXPORT, module_setup => MODULE_SETUP,
);

facet_infos!(package_key, PACKAGE_KEYWORD.get().clone();
    package_build_cache => PACKAGE_BUILD_CACHE, package_extra_dep => PACKAGE_EXTRA_DEP,
    package_git_hub_release => PACKAGE_GIT_HUB_RELEASE,
    package_opt_build_cache => PACKAGE_OPT_BUILD_CACHE,
    package_opt_git_hub_release => PACKAGE_OPT_GIT_HUB_RELEASE,
    package_opt_reservoir_barrel => PACKAGE_OPT_RESERVOIR_BARREL,
    package_reservoir_barrel => PACKAGE_RESERVOIR_BARREL,
);

facet_infos!(target_key, lean_lib_kind();
    lean_lib_default => LEAN_LIB_DEFAULT, lean_lib_elab_arts => LEAN_LIB_ELAB_ARTS,
    lean_lib_extra_dep => LEAN_LIB_EXTRA_DEP, lean_lib_ir_arts => LEAN_LIB_IR_ARTS,
    lean_lib_lean_arts => LEAN_LIB_LEAN_ARTS, lean_lib_shared => LEAN_LIB_SHARED,
    lean_lib_static_export => LEAN_LIB_STATIC_EXPORT, lean_lib_static => LEAN_LIB_STATIC,
);

facet_infos!(target_key, LEAN_EXE_KEYWORD.get().clone(); lean_exe_exe => LEAN_EXE_EXE);

facet_infos!(target_key, EXTERN_LIB_KEYWORD.get().clone();
    extern_lib_dynlib => EXTERN_LIB_DYNLIB, extern_lib_shared => EXTERN_LIB_SHARED,
    extern_lib_static => EXTERN_LIB_STATIC,
);

facet_infos!(target_key, INPUT_FILE_KEYWORD.get().clone(); input_file_default => INPUT_FILE_DEFAULT);

facet_infos!(target_key, INPUT_DIR_KEYWORD.get().clone(); input_dir_default => INPUT_DIR_DEFAULT);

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
    input => MODULE_INPUT, imports => MODULE_IMPORTS, trans_imports => MODULE_TRANS_IMPORTS,
    precompile_imports => MODULE_PRECOMPILE_IMPORTS, presetup => MODULE_PRESETUP,
    module_dynlib => MODULE_DYNLIB,
);

facet_infos!(target_key, lean_lib_kind(); modules => LEAN_LIB_MODULES);

facet_infos!(package_key, PACKAGE_KEYWORD.get().clone();
    package_deps => PACKAGE_DEPS, trans_deps => PACKAGE_TRANS_DEPS,
    default_modules => PACKAGE_DEFAULT_MODULES,
);

/// `Lake.Module.key`: `.packageModule pkg.keyName name`.
pub fn module_key_port(m: Obj) -> Obj {
    module_key(&m)
}

/// `Lake.ConfigTarget.key`: `.packageTarget pkg.keyName name`.
pub fn config_target_key(_kind: &Name, t: &Obj) -> Obj {
    target_key(t)
}

/// `BuildKey.facet target facet` (constructor 4).
fn facet_key(target: Obj, facet: &Name) -> Obj {
    Obj::new_ctor(4, [target, facet.clone().into_obj()], 0).finish()
}

/// `Lake.LeanExe.exeBuildKey`.
pub fn exe_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), LEAN_EXE_EXE.get())
}

/// `Lake.ExternLib.staticBuildKey`.
pub fn static_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), EXTERN_LIB_STATIC.get())
}

/// `Lake.ExternLib.sharedBuildKey`.
pub fn shared_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), EXTERN_LIB_SHARED.get())
}

/// `Lake.ExternLib.dynlibBuildKey`.
pub fn dynlib_build_key(t: &Obj) -> Obj {
    facet_key(target_key(t), EXTERN_LIB_DYNLIB.get())
}

/// `Lake.Module.facetCore facet self`.
pub fn module_facet_core(facet: Name, m: Obj) -> Obj {
    let key = module_key(&m);
    info(key, MODULE_KEYWORD.get().clone(), m, &facet)
}

/// `kind ++ facet`.
fn qualified(kind: &Name, facet: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(kind.clone(), facet)
}

/// `Lake.Module.facet facet self`: the facet qualified by `module`.
pub fn module_facet(facet: Name, m: Obj) -> Obj {
    module_facet_core(qualified(MODULE_KEYWORD.get(), facet), m)
}

/// `Lake.Package.target target self`: `BuildInfo.target` (constructor 0).
pub fn target(t: Name, pkg: Obj) -> Obj {
    Obj::new_ctor(0, [pkg, t.into_obj()], 0).finish()
}

/// `Lake.Package.facetCore facet self`.
pub fn package_facet_core(facet: Name, pkg: Obj) -> Obj {
    let key = package_key(&pkg);
    info(key, PACKAGE_KEYWORD.get().clone(), pkg, &facet)
}

/// `Lake.Package.facet facet self`.
pub fn package_facet(facet: Name, pkg: Obj) -> Obj {
    package_facet_core(qualified(PACKAGE_KEYWORD.get(), facet), pkg)
}

fn target_facet_core(kind: Name, facet: Name, t: Obj) -> Obj {
    let key = target_key(&t);
    info(key, kind, t, &facet)
}

/// `Lake.LeanLib.facetCore facet self`.
pub fn lean_lib_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(lean_lib_kind(), facet, t)
}

/// `Lake.LeanLib.facet facet self`.
pub fn lean_lib_facet(facet: Name, t: Obj) -> Obj {
    lean_lib_facet_core(qualified(&lean_lib_kind(), facet), t)
}

/// `Lake.LeanExe.facetCore facet self`.
pub fn lean_exe_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(LEAN_EXE_KEYWORD.get().clone(), facet, t)
}

/// `Lake.ExternLib.facetCore facet self`.
pub fn extern_lib_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(EXTERN_LIB_KEYWORD.get().clone(), facet, t)
}

/// `Lake.InputFile.facetCore facet self`.
pub fn input_file_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(INPUT_FILE_KEYWORD.get().clone(), facet, t)
}

/// `Lake.InputDir.facetCore facet self`.
pub fn input_dir_facet_core(facet: Name, t: Obj) -> Obj {
    target_facet_core(INPUT_DIR_KEYWORD.get().clone(), facet, t)
}
