//! The facet configurations of `Lake/Build/Library.lean` and `Lake/Build/Package.lean`
//! (spec 002 FR16) and their kinds' initial facet maps (see `facets_small` for the shape). The
//! facets whose `fetchFn` or `format` is a lambda of the source are closures of that lambda's
//! compiled symbol, over the same fixed arguments (facet names, data kinds) compiled Lean gives it.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};

use super::facets_small::facet_config;

lean_obj::global! {
    /// `Lake.LeanLib.keyword`.
    pub static LEAN_LIB_KEYWORD: Obj = "l_Lake_LeanLib_keyword";
    /// `Lake.Package.keyword`.
    pub static PACKAGE_KEYWORD: Obj = "l_Lake_Package_keyword";
    /// `Lake.instDataKindUnit`.
    pub static DATA_KIND_UNIT: Obj = "l_Lake_instDataKindUnit";
    /// `Lake.instDataKindBool`.
    pub static DATA_KIND_BOOL: Obj = "l_Lake_instDataKindBool";
    /// `Lake.instDataKindFilePath`.
    pub static DATA_KIND_FILE_PATH: Obj = "l_Lake_instDataKindFilePath";
    /// `Lake.instDataKindDynlib`.
    pub static DATA_KIND_DYNLIB: Obj = "l_Lake_instDataKindDynlib";
    /// `Lake.Reservoir.lakeHeaders`.
    pub static RESERVOIR_LAKE_HEADERS: Obj = "l_Lake_Reservoir_lakeHeaders";
    /// `Lake.LeanLib.defaultFacet`.
    pub static LIB_DEFAULT: Obj = "l_Lake_LeanLib_defaultFacet";
    /// `Lake.LeanLib.modulesFacet`.
    pub static LIB_MODULES: Obj = "l_Lake_LeanLib_modulesFacet";
    /// `Lake.LeanLib.leanArtsFacet`.
    pub static LIB_LEAN_ARTS: Obj = "l_Lake_LeanLib_leanArtsFacet";
    /// `Lake.LeanLib.staticFacet`.
    pub static LIB_STATIC: Obj = "l_Lake_LeanLib_staticFacet";
    /// `Lake.LeanLib.staticExportFacet`.
    pub static LIB_STATIC_EXPORT: Obj = "l_Lake_LeanLib_staticExportFacet";
    /// `Lake.LeanLib.sharedFacet`.
    pub static LIB_SHARED: Obj = "l_Lake_LeanLib_sharedFacet";
    /// `Lake.LeanLib.extraDepFacet`.
    pub static LIB_EXTRA_DEP: Obj = "l_Lake_LeanLib_extraDepFacet";
    /// `Lake.Package.depsFacet`.
    pub static PKG_DEPS: Obj = "l_Lake_Package_depsFacet";
    /// `Lake.Package.transDepsFacet`.
    pub static PKG_TRANS_DEPS: Obj = "l_Lake_Package_transDepsFacet";
    /// `Lake.Package.defaultModulesFacet`.
    pub static PKG_DEFAULT_MODULES: Obj = "l_Lake_Package_defaultModulesFacet";
    /// `Lake.Package.extraDepFacet`.
    pub static PKG_EXTRA_DEP: Obj = "l_Lake_Package_extraDepFacet";
    /// `Lake.Package.optBuildCacheFacet`.
    pub static PKG_OPT_BUILD_CACHE: Obj = "l_Lake_Package_optBuildCacheFacet";
    /// `Lake.Package.buildCacheFacet`.
    pub static PKG_BUILD_CACHE: Obj = "l_Lake_Package_buildCacheFacet";
    /// `Lake.Package.optArtifactCacheFacet` (v4.37).
    pub static PKG_OPT_ARTIFACT_CACHE: Obj = "l_Lake_Package_optArtifactCacheFacet";
    /// `Lake.Package.artifactCacheFacet` (v4.37).
    pub static PKG_ARTIFACT_CACHE: Obj = "l_Lake_Package_artifactCacheFacet";
    /// `Lake.Package.optReservoirBarrelFacet`.
    pub static PKG_OPT_BARREL: Obj = "l_Lake_Package_optReservoirBarrelFacet";
    /// `Lake.Package.reservoirBarrelFacet`.
    pub static PKG_BARREL: Obj = "l_Lake_Package_reservoirBarrelFacet";
    /// `Lake.Package.optGitHubReleaseFacet`.
    pub static PKG_OPT_GITHUB_RELEASE: Obj = "l_Lake_Package_optGitHubReleaseFacet";
    /// `Lake.Package.gitHubReleaseFacet`.
    pub static PKG_GITHUB_RELEASE: Obj = "l_Lake_Package_gitHubReleaseFacet";
}

lean_obj::import! {
    pap fn lib_rec_collect_local_modules() -> Closure = "l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___boxed" / 8;
    pap fn lib_lean_arts_fetch() -> Closure = "l_Lake_LeanLib_leanArtsFacetConfig___lam__0___boxed" / 8;
    pap fn lib_static_fetch() -> Closure = "l_Lake_LeanLib_staticFacetConfig___lam__0___boxed" / 8;
    pap fn lib_static_export_fetch() -> Closure = "l_Lake_LeanLib_staticExportFacetConfig___lam__0___boxed" / 8;
    pap fn lib_rec_build_shared() -> Closure = "l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___boxed" / 8;
    pap fn lib_rec_build_extra_dep_targets() -> Closure = "l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___boxed" / 8;
    pap fn lib_rec_build_default_facets() -> Closure = "l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___boxed" / 8;

    pap fn pkg_rec_fetch_deps() -> Closure = "l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___boxed" / 8;
    pap fn pkg_rec_collect_default_modules() -> Closure = "l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed" / 8;
    pap fn pkg_rec_compute_trans_deps() -> Closure = "l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___boxed" / 8;
    pap fn pkg_fetch_opt_build_cache_core() -> Closure = "l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore___boxed" / 8;
    pap fn pkg_rec_build_extra_dep_targets() -> Closure = "l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___boxed" / 8;
    pap fn pkg_build_cache_fetch(opt: Obj, facet: Obj, kind: Obj) -> Closure = "l_Lake_Package_buildCacheFacetConfig___lam__2___boxed" / 11;
    pap fn pkg_opt_artifact_cache_fetch(facet: Obj, kind: Obj) -> Closure = "l_Lake_Package_optArtifactCacheFacetConfig___lam__2___boxed" / 10;
    pap fn pkg_artifact_cache_fetch(opt: Obj, facet: Obj, kind: Obj) -> Closure = "l_Lake_Package_artifactCacheFacetConfig___lam__2___boxed" / 11;
    pap fn pkg_opt_barrel_fetch(headers: Obj, facet: Obj, kind: Obj) -> Closure = "l_Lake_Package_optBarrelFacetConfig___lam__2___boxed" / 11;
    pap fn pkg_barrel_fetch(opt: Obj, facet: Obj, kind: Obj) -> Closure = "l_Lake_Package_barrelFacetConfig___lam__2___boxed" / 11;
    pap fn pkg_opt_github_release_fetch(empty: Obj, facet: Obj, kind: Obj, zero: Obj) -> Closure = "l_Lake_Package_optGitHubReleaseFacetConfig___lam__2___boxed" / 12;
    pap fn pkg_github_release_fetch(opt: Obj, facet: Obj, kind: Obj) -> Closure = "l_Lake_Package_gitHubReleaseFacetConfig___lam__2___boxed" / 11;
    /// The format of a `Unit` output (the package's).
    pap fn pkg_format_unit() -> Closure = "l_Lake_Package_extraDepFacetConfig___lam__0___boxed" / 2;
}

/// The format of a `Unit` output (the library's).
fn lib_format_unit() -> Closure {
    {
        lean_obj::import! {
            pap fn p() -> Closure = "l_Lake_LeanLib_elabArtsFacetConfig___lam__0___boxed" / 2;
        }
        p()
    }
}

fn g(x: &'static lean_obj::ffi::Global<Obj>) -> Obj {
    x.get().clone()
}

fn c(x: Closure) -> Obj {
    x.into_obj()
}

macro_rules! configs {
    ($($(#[$doc:meta])* $f:ident / $s:ident = $e:expr;)*) => {$(
        static $s: LeanLazy<Obj> = LeanLazy::new(|| $e);
        $(#[$doc])*
        pub fn $f() -> Obj {
            $s.get().clone()
        }
    )*};
}

static LIB_MODULES_CONFIG: LeanLazy<Obj> = LeanLazy::new(|| {
    facet_config(
        g(&LEAN_LIB_KEYWORD),
        c(lib_rec_collect_local_modules()),
        Obj::boxed(0),
        c(lib_format_modules()),
        false,
        true,
    )
});

// spec 036 FR4: `LeanLib.{elabArts,irArts}` facets were added in v4.36.

lean_obj::global! {
    /// `Lake.LeanLib.elabArtsFacet`.
    pub static LIB_ELAB_ARTS: Obj = "l_Lake_LeanLib_elabArtsFacet";
    /// `Lake.LeanLib.irArtsFacet`.
    pub static LIB_IR_ARTS: Obj = "l_Lake_LeanLib_irArtsFacet";
}
lean_obj::import! {
    pap fn lib_rec_build_elab_arts() -> Closure = "l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___boxed" / 8;
    pap fn lib_rec_build_ir_arts() -> Closure = "l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___boxed" / 8;
}
configs! {
    /// `Lake.LeanLib.elabArtsFacetConfig`: `mkFacetJobConfig recBuildElabArts`.
    #[lean_obj::lean_export("Lake.LeanLib.elabArtsFacetConfig", module = "Lake.Build.Library")] lean_lib_elab_arts_facet_config / LIB_ELAB_ARTS_CONFIG =
        facet_config(g(&LEAN_LIB_KEYWORD), c(lib_rec_build_elab_arts()), g(&DATA_KIND_UNIT), c(lib_format_unit()), true, true);
    /// `Lake.LeanLib.irArtsFacetConfig`: `mkFacetJobConfig recBuildIRArts`.
    #[lean_obj::lean_export("Lake.LeanLib.irArtsFacetConfig", module = "Lake.Build.Library")] lean_lib_ir_arts_facet_config / LIB_IR_ARTS_CONFIG =
        facet_config(g(&LEAN_LIB_KEYWORD), c(lib_rec_build_ir_arts()), g(&DATA_KIND_UNIT), c(lib_format_unit()), true, true);
}

configs! {
    /// `Lake.LeanLib.leanArtsFacetConfig` (not memoized on >= v4.36; memoized `recBuildLean` on <= v4.35).
    #[lean_obj::lean_export("Lake.LeanLib.leanArtsFacetConfig", module = "Lake.Build.Library")] lean_lib_lean_arts_facet_config / LIB_LEAN_ARTS_CONFIG =
        facet_config(
            g(&LEAN_LIB_KEYWORD),

                c(lib_lean_arts_fetch())
            ,
            g(&DATA_KIND_UNIT),
            c(lib_format_unit()),
            true,
             false ,
        );
    /// `Lake.LeanLib.staticFacetConfig`.
    #[lean_obj::lean_export("Lake.LeanLib.staticFacetConfig", module = "Lake.Build.Library")] lean_lib_static_facet_config / LIB_STATIC_CONFIG =
        facet_config(g(&LEAN_LIB_KEYWORD), c(lib_static_fetch()), g(&DATA_KIND_FILE_PATH), c(lib_format_file_path()), true, true);
    /// `Lake.LeanLib.staticExportFacetConfig`.
    #[lean_obj::lean_export("Lake.LeanLib.staticExportFacetConfig", module = "Lake.Build.Library")] lean_lib_static_export_facet_config / LIB_STATIC_EXPORT_CONFIG =
        facet_config(g(&LEAN_LIB_KEYWORD), c(lib_static_export_fetch()), g(&DATA_KIND_FILE_PATH), c(lib_format_file_path()), true, true);
    /// `Lake.LeanLib.sharedFacetConfig`: `mkFacetJobConfig recBuildShared`.
    #[lean_obj::lean_export("Lake.LeanLib.sharedFacetConfig", module = "Lake.Build.Library")] lean_lib_shared_facet_config / LIB_SHARED_CONFIG =
        facet_config(g(&LEAN_LIB_KEYWORD), c(lib_rec_build_shared()), g(&DATA_KIND_DYNLIB), c(lib_format_dynlib()), true, true);
    /// `Lake.LeanLib.extraDepFacetConfig`: `mkFacetJobConfig recBuildExtraDepTargets`.
    #[lean_obj::lean_export("Lake.LeanLib.extraDepFacetConfig", module = "Lake.Build.Library")] lean_lib_extra_dep_facet_config / LIB_EXTRA_DEP_CONFIG =
        facet_config(g(&LEAN_LIB_KEYWORD), c(lib_rec_build_extra_dep_targets()), g(&DATA_KIND_UNIT), c(lib_format_unit()), true, true);
    /// `Lake.LeanLib.defaultFacetConfig`: `mkFacetJobConfig recBuildDefaultFacets`.
    #[lean_obj::lean_export("Lake.LeanLib.defaultFacetConfig", module = "Lake.Build.Library")] lean_lib_default_facet_config / LIB_DEFAULT_CONFIG =
        facet_config(g(&LEAN_LIB_KEYWORD), c(lib_rec_build_default_facets()), g(&DATA_KIND_UNIT), c(lib_format_unit()), true, true);

    /// `Lake.Package.depsFacetConfig`: `mkFacetJobConfig recFetchDeps (buildable := false)`.
    #[lean_obj::lean_export("Lake.Package.depsFacetConfig", module = "Lake.Build.Package")] package_deps_facet_config / PKG_DEPS_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_rec_fetch_deps()), Obj::boxed(0), c(pkg_format_deps()), false, true);
    /// `Lake.Package.transDepsFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.transDepsFacetConfig", module = "Lake.Build.Package")] package_trans_deps_facet_config / PKG_TRANS_DEPS_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_rec_compute_trans_deps()), Obj::boxed(0), c(pkg_format_deps()), false, true);
    /// `Lake.Package.defaultModulesFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.defaultModulesFacetConfig", module = "Lake.Build.Package")] package_default_modules_facet_config / PKG_DEFAULT_MODULES_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_rec_collect_default_modules()), Obj::boxed(0), c(pkg_format_default_modules()), false, true);
    /// `Lake.Package.optBuildCacheFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.optBuildCacheFacetConfig", module = "Lake.Build.Package")] package_opt_build_cache_facet_config / PKG_OPT_BUILD_CACHE_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_fetch_opt_build_cache_core()), g(&DATA_KIND_BOOL), c(pkg_format_bool()), true, true);
    /// `Lake.Package.extraDepFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.extraDepFacetConfig", module = "Lake.Build.Package")] package_extra_dep_facet_config / PKG_EXTRA_DEP_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_rec_build_extra_dep_targets()), g(&DATA_KIND_UNIT), c(pkg_format_unit()), true, true);
    /// `Lake.Package.buildCacheFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.buildCacheFacetConfig", module = "Lake.Build.Package")] package_build_cache_facet_config / PKG_BUILD_CACHE_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_build_cache_fetch(g(&PKG_OPT_BUILD_CACHE), g(&PKG_BUILD_CACHE), g(&DATA_KIND_UNIT))), g(&DATA_KIND_UNIT), c(pkg_format_unit()), true, true);
    /// `Lake.Package.optArtifactCacheFacetConfig` (v4.37): `mkOptBuildCacheFacetConfig
    /// fetchArtifactCache`.
    #[lean_obj::lean_export("Lake.Package.optArtifactCacheFacetConfig", module = "Lake.Build.Package")] package_opt_artifact_cache_facet_config / PKG_OPT_ARTIFACT_CACHE_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_opt_artifact_cache_fetch(g(&PKG_OPT_ARTIFACT_CACHE), g(&DATA_KIND_BOOL))), g(&DATA_KIND_BOOL), c(pkg_format_bool()), true, true);
    /// `Lake.Package.artifactCacheFacetConfig` (v4.37): `mkBuildCacheFacetConfig
    /// optArtifactCacheFacet "artifact cache"`.
    #[lean_obj::lean_export("Lake.Package.artifactCacheFacetConfig", module = "Lake.Build.Package")] package_artifact_cache_facet_config / PKG_ARTIFACT_CACHE_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_artifact_cache_fetch(g(&PKG_OPT_ARTIFACT_CACHE), g(&PKG_ARTIFACT_CACHE), g(&DATA_KIND_UNIT))), g(&DATA_KIND_UNIT), c(pkg_format_unit()), true, true);
    /// `Lake.Package.optBarrelFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.optBarrelFacetConfig", module = "Lake.Build.Package")] package_opt_barrel_facet_config / PKG_OPT_BARREL_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_opt_barrel_fetch(g(&RESERVOIR_LAKE_HEADERS), g(&PKG_OPT_BARREL), g(&DATA_KIND_BOOL))), g(&DATA_KIND_BOOL), c(pkg_format_bool()), true, true);
    /// `Lake.Package.barrelFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.barrelFacetConfig", module = "Lake.Build.Package")] package_barrel_facet_config / PKG_BARREL_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_barrel_fetch(g(&PKG_OPT_BARREL), g(&PKG_BARREL), g(&DATA_KIND_UNIT))), g(&DATA_KIND_UNIT), c(pkg_format_unit()), true, true);
    /// `Lake.Package.optGitHubReleaseFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.optGitHubReleaseFacetConfig", module = "Lake.Build.Package")] package_opt_git_hub_release_facet_config / PKG_OPT_GITHUB_RELEASE_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_opt_github_release_fetch(LArray::<Obj>::new().into_obj(), g(&PKG_OPT_GITHUB_RELEASE), g(&DATA_KIND_BOOL), Nat::from_u64(0).into_obj())), g(&DATA_KIND_BOOL), c(pkg_format_bool()), true, true);
    /// `Lake.Package.gitHubReleaseFacetConfig`.
    #[lean_obj::lean_export("Lake.Package.gitHubReleaseFacetConfig", module = "Lake.Build.Package")] package_git_hub_release_facet_config / PKG_GITHUB_RELEASE_CONFIG =
        facet_config(g(&PACKAGE_KEYWORD), c(pkg_github_release_fetch(g(&PKG_OPT_GITHUB_RELEASE), g(&PKG_GITHUB_RELEASE), g(&DATA_KIND_UNIT))), g(&DATA_KIND_UNIT), c(pkg_format_unit()), true, true);
}

static LIB_MAP: LeanLazy<Obj> = LeanLazy::new(|| {
    let mut m = lib_insert(
        g(&LIB_DEFAULT),
        LIB_DEFAULT_CONFIG.get().clone(),
        Obj::boxed(1),
    );
    m = lib_insert(g(&LIB_MODULES), LIB_MODULES_CONFIG.get().clone(), m);
    for (k, v) in [
        (&LIB_LEAN_ARTS, &LIB_LEAN_ARTS_CONFIG),
        (&LIB_STATIC, &LIB_STATIC_CONFIG),
        (&LIB_STATIC_EXPORT, &LIB_STATIC_EXPORT_CONFIG),
        (&LIB_SHARED, &LIB_SHARED_CONFIG),
        (&LIB_EXTRA_DEP, &LIB_EXTRA_DEP_CONFIG),
    ] {
        m = lib_insert(g(k), v.get().clone(), m);
    }

    for (k, v) in [
        (&LIB_ELAB_ARTS, &LIB_ELAB_ARTS_CONFIG),
        (&LIB_IR_ARTS, &LIB_IR_ARTS_CONFIG),
    ] {
        m = lib_insert(g(k), v.get().clone(), m);
    }

    m
});

/// `Lake.LeanLib.initFacetConfigs`: the library's facets, in the source's order.
#[lean_obj::lean_export("Lake.LeanLib.initFacetConfigs", module = "Lake.Build.Library")]
pub fn lean_lib_init_facet_configs() -> Obj {
    LIB_MAP.get().clone()
}

/// `Lake.initLibraryFacetConfigs`: `LeanLib.initFacetConfigs`.
#[lean_obj::lean_export("Lake.initLibraryFacetConfigs", module = "Lake.Build.Library")]
pub fn init_library_facet_configs() -> Obj {
    LIB_MAP.get().clone()
}

static PKG_MAP: LeanLazy<Obj> = LeanLazy::new(|| {
    let mut m = Obj::boxed(1);
    for (k, v) in [
        (&PKG_DEPS, &PKG_DEPS_CONFIG),
        (&PKG_TRANS_DEPS, &PKG_TRANS_DEPS_CONFIG),
        (&PKG_DEFAULT_MODULES, &PKG_DEFAULT_MODULES_CONFIG),
        (&PKG_EXTRA_DEP, &PKG_EXTRA_DEP_CONFIG),
        (&PKG_OPT_BUILD_CACHE, &PKG_OPT_BUILD_CACHE_CONFIG),
        (&PKG_BUILD_CACHE, &PKG_BUILD_CACHE_CONFIG),
        (&PKG_OPT_ARTIFACT_CACHE, &PKG_OPT_ARTIFACT_CACHE_CONFIG),
        (&PKG_ARTIFACT_CACHE, &PKG_ARTIFACT_CACHE_CONFIG),
        (&PKG_OPT_BARREL, &PKG_OPT_BARREL_CONFIG),
        (&PKG_BARREL, &PKG_BARREL_CONFIG),
        (&PKG_OPT_GITHUB_RELEASE, &PKG_OPT_GITHUB_RELEASE_CONFIG),
        (&PKG_GITHUB_RELEASE, &PKG_GITHUB_RELEASE_CONFIG),
    ] {
        m = pkg_insert(g(k), v.get().clone(), m);
    }
    m
});

/// `Lake.Package.initFacetConfigs`: the package's facets, in the source's order.
#[lean_obj::lean_export("Lake.Package.initFacetConfigs", module = "Lake.Build.Package")]
pub fn package_init_facet_configs() -> Obj {
    PKG_MAP.get().clone()
}

/// `Lake.initPackageFacetConfigs`: `Package.initFacetConfigs`.
#[lean_obj::lean_export("Lake.initPackageFacetConfigs", module = "Lake.Build.Package")]
pub fn init_package_facet_configs() -> Obj {
    PKG_MAP.get().clone()
}

/// The group's `DNameMap.insert`.
fn lib_insert(k: Obj, v: Obj, t: Obj) -> Obj {
    crate::build::init_facets::dname_map_insert(k, v, t)
}

/// The group's `DNameMap.insert`.
fn pkg_insert(k: Obj, v: Obj, t: Obj) -> Obj {
    crate::build::init_facets::dname_map_insert(k, v, t)
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn lib_format_modules() -> Closure {
    super::format_query::modules()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn lib_format_file_path() -> Closure {
    super::format_query::file_path()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn lib_format_dynlib() -> Closure {
    super::format_query::dynlib()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn pkg_format_deps() -> Closure {
    super::format_query::deps()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn pkg_format_default_modules() -> Closure {
    super::format_query::modules()
}

/// `formatQuery` at the facet's output type, in Rust (build/consts/format_query.rs).
fn pkg_format_bool() -> Closure {
    super::format_query::bool_q()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.OrdHashSet.empty._at_._private.Lake.Build.Library.0.Lake.LeanLib.recBuildShared.spec_5", module = "Lake.Build.Library")] pub c_l_lake_ordhashset_empty_at_00_private_lake_build_library_0_lake_leanlib_recbuildshared_spec_5 "Lake.OrdHashSet.empty._at_._private.Lake.Build.Library.0.Lake.LeanLib.recBuildShared.spec_5" = {
        let _x_1 = nat(0);
        let v345_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v406_x_1 = boxed(0);
        let v406_x_2 = nat(16);
        let v407_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v406_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v406_x_1.clone(); n])) };
        let v407_x_2 = nat(0);
        let v345_x_2 = ctor(0, [v407_x_2.clone(), v407_x_1.clone()], 0).finish();
        ctor(0, [v345_x_2.clone(), v345_x_1.clone()], 0).finish()
    } }
}
