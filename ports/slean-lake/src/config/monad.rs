//! Port of Lake's `Lake.Config.Monad` (`src/lake/Lake/Config/Monad.lean`): the accessors of the
//! Lake configuration monads (`MonadWorkspace`, `MonadLake`, `MonadLakeEnv`), each a `Functor.map`
//! of a projection over the monad's workspace or environment.
//!
//! Each accessor is generic in the monad: it takes the reader action (`getWorkspace`, `read`)
//! and the `Functor` instance, and maps over it the closure of its projection, a pap of the
//! projection's exported symbol (the shape compiled code builds). Layouts: a `Workspace` holds
//! `lakeEnv` (0) and `packages` (4, the root first); an `Env` holds `lake` (0), `lean` (1),
//! `elan?` (2), `pkgUrlMap` (5), `enableArtifactCache?` (6), `restoreAllArtifacts?` (7),
//! `toolchain` (19) and the `noCache` byte (0); a `Package` its `config` (6), whose
//! `enableArtifactCache?` is field 24 and `restoreAllArtifacts?` field 25.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Bind, Functor, MonadLiftT, MonadReaderOf, MonadStateOf, Name};
use lean_types::init::system::file_path::FilePath;

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a structure").field(i).clone()
}

/// `f <$> x` in the monad of the `Functor` instance (its `map`, field 0).
fn fmap(functor: &Functor<Obj>, f: Obj, x: Obj) -> Obj {
    let map = field(functor.as_obj(), 0);
    Closure::from_obj(map).into_apply(vec![Obj::boxed(0), Obj::boxed(0), f, x])
}

/// The workspace's root package (`packages[0]`).
fn root(ws: &Obj) -> Obj {
    LArray::<Obj>::cast_ref(ws.ctor().expect("a Workspace").field(4))
        .get(0)
        .expect("a root package")
        .clone()
}

/// An `Option Bool`'s value, if any.
fn opt_bool(o: &Obj) -> Option<u8> {
    o.ctor().map(|c| c.field(0).unbox().expect("a Bool") as u8)
}

lean_obj::import! {
    pap fn root_package_pap() -> Closure = "l_Lake_getRootPackage___redArg___lam__0___boxed" / 1;
    pap fn find_package_by_key_pap(key: Obj) -> Closure = "l_Lake_findPackageByKey_x3f___redArg___lam__0" / 2;
    pap fn find_package_by_name_pap(name: Obj) -> Closure = "l_Lake_findPackageByName_x3f___redArg___lam__1" / 2;
    pap fn find_package_pap(name: Obj) -> Closure = "l_Lake_findPackage_x3f___redArg___lam__0" / 2;
    pap fn find_module_pap(name: Obj) -> Closure = "l_Lake_findModule_x3f___redArg___lam__0___boxed" / 2;
    pap fn find_modules_pap(name: Obj) -> Closure = "l_Lake_findModules___redArg___lam__0___boxed" / 2;
    pap fn find_module_by_src_pap(path: Obj) -> Closure = "l_Lake_findModuleBySrc_x3f___redArg___lam__0___boxed" / 2;
    pap fn find_lean_exe_pap(name: Obj) -> Closure = "l_Lake_findLeanExe_x3f___redArg___lam__0___boxed" / 2;
    pap fn find_lean_lib_pap(name: Obj) -> Closure = "l_Lake_findLeanLib_x3f___redArg___lam__0___boxed" / 2;
    pap fn find_extern_lib_pap(name: Obj) -> Closure = "l_Lake_findExternLib_x3f___redArg___lam__0___boxed" / 2;
    pap fn server_options_pap() -> Closure = "l_Lake_getServerOptions___redArg___lam__0___boxed" / 1;
    pap fn lean_options_pap() -> Closure = "l_Lake_getLeanOptions___redArg___lam__0___boxed" / 1;
    pap fn lean_args_pap() -> Closure = "l_Lake_getLeanArgs___redArg___lam__0___boxed" / 1;
    pap fn ws_lean_path_pap() -> Closure = "l_Lake_Workspace_leanPath___boxed" / 1;
    pap fn ws_lean_src_path_pap() -> Closure = "l_Lake_Workspace_leanSrcPath___boxed" / 1;
    pap fn ws_shared_lib_path_pap() -> Closure = "l_Lake_Workspace_sharedLibPath___boxed" / 1;
    pap fn ws_augmented_lean_path_pap() -> Closure = "l_Lake_Workspace_augmentedLeanPath___boxed" / 1;
    pap fn ws_augmented_lean_src_path_pap() -> Closure = "l_Lake_Workspace_augmentedLeanSrcPath___boxed" / 1;
    pap fn ws_augmented_shared_lib_path_pap() -> Closure = "l_Lake_Workspace_augmentedSharedLibPath" / 1;
    pap fn ws_augmented_env_vars_pap() -> Closure = "l_Lake_Workspace_augmentedEnvVars" / 1;
    pap fn lake_cache_pap() -> Closure = "l_Lake_getLakeCache___redArg___lam__0___boxed" / 1;
    pap fn get_artifact_pap(descr: Obj, lift: Obj) -> Closure = "l_Lake_getArtifact_x3f___redArg___lam__1" / 3;
    pap fn cache_get_artifact_pap(cache: Obj, descr: Obj) -> Closure = "l_Lake_Cache_getArtifact_x3f___boxed" / 3;
    pap fn restore_all_artifacts_pap(pkg: Obj) -> Closure = "l_Lake_Package_restoreAllArtifacts___redArg___lam__0___boxed" / 2;
    pap fn artifact_cache_readable_pap(pkg: Obj) -> Closure = "l_Lake_Package_isArtifactCacheReadable___redArg___lam__0___boxed" / 2;
    pap fn artifact_cache_writable_pap(pkg: Obj) -> Closure = "l_Lake_Package_isArtifactCacheWritable___redArg___lam__0___boxed" / 2;
    pap fn no_cache_pap() -> Closure = "l_Lake_getNoCache___redArg___lam__0___boxed" / 1;
    pap fn try_cache_pap() -> Closure = "l_Lake_getTryCache___redArg___lam__0___boxed" / 1;
    pap fn pkg_url_map_pap() -> Closure = "l_Lake_getPkgUrlMap___redArg___lam__0___boxed" / 1;
    pap fn elan_toolchain_pap() -> Closure = "l_Lake_getElanToolchain___redArg___lam__0___boxed" / 1;
    pap fn env_lean_path_pap() -> Closure = "l_Lake_Env_leanPath___boxed" / 1;
    pap fn env_lean_src_path_pap() -> Closure = "l_Lake_Env_leanSrcPath___boxed" / 1;
    pap fn env_shared_lib_path_pap() -> Closure = "l_Lake_Env_sharedLibPath" / 1;
    pap fn elan_install_pap() -> Closure = "l_Lake_getElanInstall_x3f___redArg___lam__0___boxed" / 1;
    pap fn elan_home_pap() -> Closure = "l_Lake_getElanHome_x3f___redArg___lam__0" / 1;
    pap fn elan_pap() -> Closure = "l_Lake_getElan_x3f___redArg___lam__0" / 1;
    pap fn lean_install_pap() -> Closure = "l_Lake_getLeanInstall___redArg___lam__0___boxed" / 1;
    pap fn lean_sysroot_pap() -> Closure = "l_Lake_getLeanSysroot___redArg___lam__0___boxed" / 1;
    pap fn lean_src_dir_pap() -> Closure = "l_Lake_getLeanSrcDir___redArg___lam__0___boxed" / 1;
    pap fn lean_lib_dir_pap() -> Closure = "l_Lake_getLeanLibDir___redArg___lam__0___boxed" / 1;
    pap fn lean_include_dir_pap() -> Closure = "l_Lake_getLeanIncludeDir___redArg___lam__0___boxed" / 1;
    pap fn lean_system_lib_dir_pap() -> Closure = "l_Lake_getLeanSystemLibDir___redArg___lam__0___boxed" / 1;
    pap fn lean_pap() -> Closure = "l_Lake_getLean___redArg___lam__0___boxed" / 1;
    pap fn leanir_pap() -> Closure = "l_Lake_getLeanir___redArg___lam__0___boxed" / 1;
    pap fn leanc_pap() -> Closure = "l_Lake_getLeanc___redArg___lam__0___boxed" / 1;
    pap fn leantar_pap() -> Closure = "l_Lake_getLeantar___redArg___lam__0___boxed" / 1;
    pap fn lean_shared_dynlib_pap() -> Closure = "l_Lake_getLeanSharedDynlib___redArg___lam__0___boxed" / 1;
    pap fn lean_shared_dynlibs_pap() -> Closure = "l_Lake_getLeanSharedDynlibs___redArg___lam__0___boxed" / 1;
    pap fn lean_shared_lib_pap() -> Closure = "l_Lake_getLeanSharedLib___redArg___lam__0___boxed" / 1;
    pap fn lean_ar_pap() -> Closure = "l_Lake_getLeanAr___redArg___lam__0___boxed" / 1;
    pap fn lean_cc_pap() -> Closure = "l_Lake_getLeanCc___redArg___lam__0___boxed" / 1;
    pap fn lean_cc_q_pap() -> Closure = "l_Lake_LeanInstall_leanCc_x3f___boxed" / 1;
    pap fn lean_link_shared_flags_pap() -> Closure = "l_Lake_getLeanLinkSharedFlags___redArg___lam__0___boxed" / 1;
    pap fn lake_install_pap() -> Closure = "l_Lake_getLakeInstall___redArg___lam__0___boxed" / 1;
    pap fn lake_home_pap() -> Closure = "l_Lake_getLakeHome___redArg___lam__0___boxed" / 1;
    pap fn lake_src_dir_pap() -> Closure = "l_Lake_getLakeSrcDir___redArg___lam__0___boxed" / 1;
    pap fn lake_lib_dir_pap() -> Closure = "l_Lake_getLakeLibDir___redArg___lam__0___boxed" / 1;
    pap fn lake_pap() -> Closure = "l_Lake_getLake___redArg___lam__0___boxed" / 1;
    pap fn lake_shared_dynlib_pap() -> Closure = "l_Lake_getLakeSharedDynlib___redArg___lam__0___boxed" / 1;
    pap fn mk_lake_context_pap() -> Closure = "l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg___lam__0___boxed" / 1;
    pap fn context_workspace_pap() -> Closure = "l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg___lam__0___boxed" / 1;
    pap fn lake_env_of_ws_pap() -> Closure = "l_Lake_instMonadLakeEnvOfMonadWorkspaceOfFunctor___redArg___lam__0___boxed" / 1;
}

// ----- Running and the instances between the monads

/// `Lake.LakeEnvT.run env self`: `ReaderT.run self env`.
#[lean_obj::lean_export("Lake.LakeEnvT.run", erased = [0, 1], red_arg(x2, x3))]
pub fn lake_env_t_run(env: Obj, x: Obj) -> Obj {
    Closure::from_obj(x).into_apply(vec![env])
}

/// `Lake.mkLakeContext ws`: the context is its workspace.
#[lean_obj::lean_export("Lake.mkLakeContext", boxed)]
pub fn mk_lake_context(ws: &Obj) -> Obj {
    ws.clone()
}

/// `Lake.Workspace.runLakeT ws x`: `x.run (mkLakeContext ws)`.
#[lean_obj::lean_export("Lake.Workspace.runLakeT", erased = [0, 1], red_arg(x2, x3))]
pub fn workspace_run_lake_t(ws: Obj, x: Obj) -> Obj {
    Closure::from_obj(x).into_apply(vec![ws])
}

/// `Lake.Context.workspace self`: `self.opaqueWs.get` (the context is its workspace).
#[lean_obj::lean_export("Lake.Context.workspace", boxed)]
pub fn context_workspace(ctx: &Obj) -> Obj {
    ctx.clone()
}

/// `Lake.instMonadWorkspaceOfMonadReaderOfWorkspace`: `getWorkspace := read`.
#[lean_obj::lean_export("Lake.instMonadWorkspaceOfMonadReaderOfWorkspace", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn inst_monad_workspace_of_monad_reader(read: &MonadReaderOf<Obj>) -> Obj {
    read.as_obj().clone()
}

/// `Lake.instMonadWorkspaceOfMonadStateOfWorkspace`: `getWorkspace := get` (the state's `get`,
/// field 0).
#[lean_obj::lean_export("Lake.instMonadWorkspaceOfMonadStateOfWorkspace", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn inst_monad_workspace_of_monad_state(state: &MonadStateOf<Obj>) -> Obj {
    field(state.as_obj(), 0)
}

/// `Lake.instMonadLakeOfMonadWorkspaceOfFunctor`: `read := (mkLakeContext ·) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.instMonadLakeOfMonadWorkspaceOfFunctor", erased = [0], red_arg(x1, x2))]
pub fn inst_monad_lake_of_monad_workspace(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, mk_lake_context_pap().into_obj(), get_ws)
}

/// `Lake.instMonadLakeOfMonadWorkspaceOfFunctor._redArg._lam_0`: `mkLakeContext`.
#[lean_obj::lean_export("Lake.instMonadLakeOfMonadWorkspaceOfFunctor._redArg._lam_0", boxed)]
pub fn inst_monad_lake_of_monad_workspace_lam_0(ws: &Obj) -> Obj {
    ws.clone()
}

/// `Lake.instMonadWorkspaceOfMonadLakeOfFunctor`: `getWorkspace := (·.workspace) <$> read`.
#[lean_obj::lean_export("Lake.instMonadWorkspaceOfMonadLakeOfFunctor", erased = [0], red_arg(x1, x2))]
pub fn inst_monad_workspace_of_monad_lake(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, context_workspace_pap().into_obj(), read)
}

/// `Lake.instMonadWorkspaceOfMonadLakeOfFunctor._redArg._lam_0`: `Context.workspace`.
#[lean_obj::lean_export("Lake.instMonadWorkspaceOfMonadLakeOfFunctor._redArg._lam_0", boxed)]
pub fn inst_monad_workspace_of_monad_lake_lam_0(ctx: &Obj) -> Obj {
    ctx.clone()
}

/// `Lake.instMonadLakeEnvOfMonadWorkspaceOfFunctor`: `read := (·.lakeEnv) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.instMonadLakeEnvOfMonadWorkspaceOfFunctor", erased = [0], red_arg(x1, x2))]
pub fn inst_monad_lake_env_of_monad_workspace(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, lake_env_of_ws_pap().into_obj(), get_ws)
}

/// `Lake.instMonadLakeEnvOfMonadWorkspaceOfFunctor._redArg._lam_0`: `Workspace.lakeEnv`.
#[lean_obj::lean_export("Lake.instMonadLakeEnvOfMonadWorkspaceOfFunctor._redArg._lam_0", boxed)]
pub fn inst_monad_lake_env_of_monad_workspace_lam_0(ws: &Obj) -> Obj {
    field(ws, 0)
}

// ----- The workspace accessors (`[MonadWorkspace m] [Functor m]`)

/// `Lake.getRootPackage`: `(·.root) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getRootPackage", erased = [0], red_arg(x1, x2))]
pub fn get_root_package(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, root_package_pap().into_obj(), get_ws)
}

/// `Lake.getRootPackage._redArg._lam_0`: `Workspace.root`.
#[lean_obj::lean_export("Lake.getRootPackage._redArg._lam_0", boxed)]
pub fn get_root_package_lam_0(ws: &Obj) -> Obj {
    root(ws)
}

/// `Lake.findPackageByKey? keyName`: `(·.findPackageByKey? keyName) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findPackageByKey?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_package_by_key_q(get_ws: Obj, functor: Functor<Obj>, key: Name) -> Obj {
    fmap(
        &functor,
        find_package_by_key_pap(key.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findPackageByKey?._redArg._lam_0`: `Workspace.findPackageByKey?`.
#[lean_obj::lean_export("Lake.findPackageByKey?._redArg._lam_0")]
pub fn find_package_by_key_q_lam_0(key: Obj, ws: Obj) -> Obj {
    crate::config::config_target::find_package_by_key_q(Name::from_obj(key), ws).into_obj()
}

/// `Lake.findPackageByName? name`: `(·.findPackageByName? name) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findPackageByName?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_package_by_name_q(get_ws: Obj, functor: Functor<Obj>, name: Name) -> Obj {
    fmap(
        &functor,
        find_package_by_name_pap(name.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findPackageByName?._redArg._lam_1`: `Workspace.findPackageByName?`.
#[lean_obj::lean_export("Lake.findPackageByName?._redArg._lam_1")]
pub fn find_package_by_name_q_lam_1(name: Obj, ws: Obj) -> Obj {
    crate::config::workspace::find_package_by_name_q(Name::from_obj(name), ws).into_obj()
}

/// `Lake.findPackage? name` (deprecated): `findPackageByKey? name`.
#[lean_obj::lean_export("Lake.findPackage?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_package_q(get_ws: Obj, functor: Functor<Obj>, name: Name) -> Obj {
    fmap(
        &functor,
        find_package_pap(name.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findPackage?._redArg._lam_0`: `Workspace.findPackageByKey?`.
#[lean_obj::lean_export("Lake.findPackage?._redArg._lam_0")]
pub fn find_package_q_lam_0(name: Obj, ws: Obj) -> Obj {
    crate::config::config_target::find_package_by_key_q(Name::from_obj(name), ws).into_obj()
}

/// `Lake.findModule? name`: `(·.findModule? name) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findModule?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_module_q(get_ws: Obj, functor: Functor<Obj>, name: Name) -> Obj {
    fmap(
        &functor,
        find_module_pap(name.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findModule?._redArg._lam_0`: `Workspace.findModule?`.
#[lean_obj::lean_export("Lake.findModule?._redArg._lam_0", boxed)]
pub fn find_module_q_lam_0(name: Obj, ws: &Obj) -> Obj {
    crate::config::config_target::workspace_find_module_q(Name::from_obj(name), ws).into_obj()
}

/// `Lake.findModules name`: `(·.findModules name) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findModules", erased = [0], red_arg(x1, x2, x3))]
pub fn find_modules(get_ws: Obj, functor: Functor<Obj>, name: Name) -> Obj {
    fmap(
        &functor,
        find_modules_pap(name.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findModules._redArg._lam_0`: `Workspace.findModules`.
#[lean_obj::lean_export("Lake.findModules._redArg._lam_0", boxed)]
pub fn find_modules_lam_0(name: Obj, ws: &Obj) -> Obj {
    crate::config::config_target::workspace_find_modules(Name::from_obj(name), ws).into_obj()
}

/// `Lake.findModuleBySrc? path`: `(·.findModuleBySrc? path) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findModuleBySrc?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_module_by_src_q(get_ws: Obj, functor: Functor<Obj>, path: FilePath) -> Obj {
    fmap(
        &functor,
        find_module_by_src_pap(path.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findModuleBySrc?._redArg._lam_0`: `Workspace.findModuleBySrc?`.
#[lean_obj::lean_export("Lake.findModuleBySrc?._redArg._lam_0", boxed)]
pub fn find_module_by_src_q_lam_0(path: Obj, ws: &Obj) -> Obj {
    crate::config::config_target::workspace_find_module_by_src_q(FilePath::from_obj(path), ws)
        .into_obj()
}

/// `Lake.findLeanExe? name`: `(·.findLeanExe? name) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findLeanExe?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_lean_exe_q(get_ws: Obj, functor: Functor<Obj>, name: Name) -> Obj {
    fmap(
        &functor,
        find_lean_exe_pap(name.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findLeanExe?._redArg._lam_0`: `Workspace.findLeanExe?`.
#[lean_obj::lean_export("Lake.findLeanExe?._redArg._lam_0", boxed)]
pub fn find_lean_exe_q_lam_0(name: &Obj, ws: &Obj) -> Obj {
    crate::config::config_target::workspace_find_lean_exe_q(Name::cast_ref(name), ws).into_obj()
}

/// `Lake.findLeanLib? name`: `(·.findLeanLib? name) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findLeanLib?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_lean_lib_q(get_ws: Obj, functor: Functor<Obj>, name: Name) -> Obj {
    fmap(
        &functor,
        find_lean_lib_pap(name.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findLeanLib?._redArg._lam_0`: `Workspace.findLeanLib?`.
#[lean_obj::lean_export("Lake.findLeanLib?._redArg._lam_0", boxed)]
pub fn find_lean_lib_q_lam_0(name: &Obj, ws: &Obj) -> Obj {
    crate::config::config_target::workspace_find_lean_lib_q(Name::cast_ref(name), ws).into_obj()
}

/// `Lake.findExternLib? name`: `(·.findExternLib? name) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.findExternLib?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_extern_lib_q(get_ws: Obj, functor: Functor<Obj>, name: Name) -> Obj {
    fmap(
        &functor,
        find_extern_lib_pap(name.into_obj()).into_obj(),
        get_ws,
    )
}

/// `Lake.findExternLib?._redArg._lam_0`: `Workspace.findExternLib?`.
#[lean_obj::lean_export("Lake.findExternLib?._redArg._lam_0", boxed)]
pub fn find_extern_lib_q_lam_0(name: &Obj, ws: &Obj) -> Obj {
    crate::config::config_target::workspace_find_extern_lib_q(Name::cast_ref(name), ws).into_obj()
}

/// `Lake.getServerOptions`: `(·.serverOptions) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getServerOptions", erased = [0], red_arg(x1, x2))]
pub fn get_server_options(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, server_options_pap().into_obj(), get_ws)
}

/// `Lake.getServerOptions._redArg._lam_0`: `Workspace.serverOptions`.
#[lean_obj::lean_export("Lake.getServerOptions._redArg._lam_0", boxed)]
pub fn get_server_options_lam_0(ws: &Obj) -> Obj {
    crate::config::workspace::server_options(ws).into_obj()
}

/// `Lake.getLeanOptions`: `(·.leanOptions) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getLeanOptions", erased = [0], red_arg(x1, x2))]
pub fn get_lean_options(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, lean_options_pap().into_obj(), get_ws)
}

/// `Lake.getLeanOptions._redArg._lam_0`: `Workspace.leanOptions`.
#[lean_obj::lean_export("Lake.getLeanOptions._redArg._lam_0", boxed)]
pub fn get_lean_options_lam_0(ws: &Obj) -> Obj {
    crate::config::workspace::lean_options(ws).into_obj()
}

/// `Lake.getLeanArgs`: `(·.leanArgs) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getLeanArgs", erased = [0], red_arg(x1, x2))]
pub fn get_lean_args(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, lean_args_pap().into_obj(), get_ws)
}

/// `Lake.getLeanArgs._redArg._lam_0`: `Workspace.leanArgs`.
#[lean_obj::lean_export("Lake.getLeanArgs._redArg._lam_0", boxed)]
pub fn get_lean_args_lam_0(ws: &Obj) -> Obj {
    crate::config::workspace::lean_args(ws).into_obj()
}

/// `Lake.getLeanPath`: `(·.leanPath) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getLeanPath", erased = [0], red_arg(x1, x2))]
pub fn get_lean_path(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, ws_lean_path_pap().into_obj(), get_ws)
}

/// `Lake.getLeanSrcPath`: `(·.leanSrcPath) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getLeanSrcPath", erased = [0], red_arg(x1, x2))]
pub fn get_lean_src_path(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, ws_lean_src_path_pap().into_obj(), get_ws)
}

/// `Lake.getSharedLibPath`: `(·.sharedLibPath) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getSharedLibPath", erased = [0], red_arg(x1, x2))]
pub fn get_shared_lib_path(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, ws_shared_lib_path_pap().into_obj(), get_ws)
}

/// `Lake.getAugmentedLeanPath`: `(·.augmentedLeanPath) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getAugmentedLeanPath", erased = [0], red_arg(x1, x2))]
pub fn get_augmented_lean_path(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, ws_augmented_lean_path_pap().into_obj(), get_ws)
}

/// `Lake.getAugmentedLeanSrcPath`: `(·.augmentedLeanSrcPath) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getAugmentedLeanSrcPath", erased = [0], red_arg(x1, x2))]
pub fn get_augmented_lean_src_path(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(
        &functor,
        ws_augmented_lean_src_path_pap().into_obj(),
        get_ws,
    )
}

/// `Lake.getAugmentedSharedLibPath`: `(·.augmentedSharedLibPath) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getAugmentedSharedLibPath", erased = [0], red_arg(x1, x2))]
pub fn get_augmented_shared_lib_path(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(
        &functor,
        ws_augmented_shared_lib_path_pap().into_obj(),
        get_ws,
    )
}

/// `Lake.getAugmentedEnv`: `(·.augmentedEnvVars) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getAugmentedEnv", erased = [0], red_arg(x1, x2))]
pub fn get_augmented_env(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, ws_augmented_env_vars_pap().into_obj(), get_ws)
}

/// `Lake.getLakeCache`: `(·.lakeCache) <$> getWorkspace`.
#[lean_obj::lean_export("Lake.getLakeCache", erased = [0], red_arg(x1, x2))]
pub fn get_lake_cache(get_ws: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, lake_cache_pap().into_obj(), get_ws)
}

/// `Lake.getLakeCache._redArg._lam_0`: `Workspace.lakeCache` (field 2).
#[lean_obj::lean_export("Lake.getLakeCache._redArg._lam_0", boxed)]
pub fn get_lake_cache_lam_0(ws: &Obj) -> Obj {
    field(ws, 2)
}

/// `Lake.getArtifact? descr` (deprecated): `getLakeCache >>= (·.getArtifact? descr)`, the bind
/// of the `Bind` instance over the lift of `Cache.getArtifact?`.
#[lean_obj::lean_export("Lake.getArtifact?", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn get_artifact_q(
    get_ws: Obj,
    functor: Functor<Obj>,
    bind: Bind<Obj>,
    lift: MonadLiftT<Obj, Obj>,
    descr: Obj,
) -> Obj {
    let cache = fmap(&functor, lake_cache_pap().into_obj(), get_ws);
    // `Bind` has one field: the instance is its `bind`.
    let k = get_artifact_pap(descr, lift.into_obj()).into_obj();
    Closure::cast_ref(bind.as_obj()).apply(vec![Obj::boxed(0), Obj::boxed(0), cache, k])
}

/// `Lake.getArtifact?._redArg._lam_1`: `fun cache => liftM (cache.getArtifact? descr)`.
#[lean_obj::lean_export("Lake.getArtifact?._redArg._lam_1")]
pub fn get_artifact_q_lam_1(descr: Obj, lift: Obj, cache: Obj) -> Obj {
    let act = cache_get_artifact_pap(cache, descr).into_obj();
    Closure::from_obj(lift).into_apply(vec![Obj::boxed(0), act])
}

/// `Lake.Package.restoreAllArtifacts self`: the package's `restoreAllArtifacts?`, else the
/// workspace's, else `false`.
#[lean_obj::lean_export("Lake.Package.restoreAllArtifacts", erased = [0], red_arg(x1, x2, x3))]
pub fn package_restore_all_artifacts(functor: Functor<Obj>, get_ws: Obj, pkg: Obj) -> Obj {
    fmap(&functor, restore_all_artifacts_pap(pkg).into_obj(), get_ws)
}

/// `Lake.Package.restoreAllArtifacts._redArg._lam_0`.
#[lean_obj::lean_export("Lake.Package.restoreAllArtifacts._redArg._lam_0", boxed)]
pub fn package_restore_all_artifacts_lam_0(pkg: &Obj, ws: &Obj) -> u8 {
    let pkg_cfg = |p: &Obj| field(&field(p, 6), 26);
    opt_bool(&pkg_cfg(pkg))
        .or_else(|| opt_bool(&field(&field(ws, 0), 7)))
        .or_else(|| opt_bool(&pkg_cfg(&root(ws))))
        .unwrap_or(0)
}

/// `self.enableArtifactCache? <|> ws.enableArtifactCache?` (the environment's, then the root
/// package's).
fn enable_artifact_cache(pkg: &Obj, ws: &Obj) -> Option<u8> {
    let pkg_cfg = |p: &Obj| field(&field(p, 6), 25);
    opt_bool(&pkg_cfg(pkg))
        .or_else(|| opt_bool(&field(&field(ws, 0), 6)))
        .or_else(|| opt_bool(&pkg_cfg(&root(ws))))
}

/// `Lake.Package.isArtifactCacheReadable self`: the artifact cache setting, else `true`.
#[lean_obj::lean_export("Lake.Package.isArtifactCacheReadable", erased = [0], red_arg(x1, x2, x3))]
pub fn package_is_artifact_cache_readable(functor: Functor<Obj>, get_ws: Obj, pkg: Obj) -> Obj {
    fmap(
        &functor,
        artifact_cache_readable_pap(pkg).into_obj(),
        get_ws,
    )
}

/// `Lake.Package.isArtifactCacheReadable._redArg._lam_0`.
#[lean_obj::lean_export("Lake.Package.isArtifactCacheReadable._redArg._lam_0", boxed)]
pub fn package_is_artifact_cache_readable_lam_0(pkg: &Obj, ws: &Obj) -> u8 {
    enable_artifact_cache(pkg, ws).unwrap_or(1)
}

/// `Lake.Package.isArtifactCacheWritable self`: the artifact cache setting, else `false`.
#[lean_obj::lean_export("Lake.Package.isArtifactCacheWritable", erased = [0], red_arg(x1, x2, x3))]
pub fn package_is_artifact_cache_writable(functor: Functor<Obj>, get_ws: Obj, pkg: Obj) -> Obj {
    fmap(
        &functor,
        artifact_cache_writable_pap(pkg).into_obj(),
        get_ws,
    )
}

/// `Lake.Package.isArtifactCacheWritable._redArg._lam_0`.
#[lean_obj::lean_export("Lake.Package.isArtifactCacheWritable._redArg._lam_0", boxed)]
pub fn package_is_artifact_cache_writable_lam_0(pkg: &Obj, ws: &Obj) -> u8 {
    enable_artifact_cache(pkg, ws).unwrap_or(0)
}

/// `Lake.Package.isArtifactCacheEnabled self` (deprecated): `isArtifactCacheWritable`.
#[lean_obj::lean_export("Lake.Package.isArtifactCacheEnabled", erased = [0], red_arg(x1, x2, x3))]
pub fn package_is_artifact_cache_enabled(functor: Functor<Obj>, get_ws: Obj, pkg: Obj) -> Obj {
    package_is_artifact_cache_writable(functor, get_ws, pkg)
}

// ----- The environment accessors (`[MonadLakeEnv m] [Functor m]`)

/// `Lake.getLakeEnv`: `read`.
#[lean_obj::lean_export("Lake.getLakeEnv", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn get_lake_env(read: &Obj) -> Obj {
    read.clone()
}

/// `Lake.getNoCache`: `(·.noCache) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getNoCache", erased = [0], boxed, red_arg(x1, x2))]
pub fn get_no_cache(read: Obj, functor: Functor<Obj>, _build: &Obj) -> Obj {
    fmap(&functor, no_cache_pap().into_obj(), read)
}

/// `Lake.getNoCache._redArg._lam_0`: `Env.noCache`.
#[lean_obj::lean_export("Lake.getNoCache._redArg._lam_0", boxed)]
pub fn get_no_cache_lam_0(env: &Obj) -> u8 {
    env.ctor().expect("an Env").u8(0)
}

/// `Lake.getTryCache`: `(!·.noCache) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getTryCache", erased = [0], boxed, red_arg(x1, x2))]
pub fn get_try_cache(read: Obj, functor: Functor<Obj>, _build: &Obj) -> Obj {
    fmap(&functor, try_cache_pap().into_obj(), read)
}

/// `Lake.getTryCache._redArg._lam_0`: `!env.noCache`.
#[lean_obj::lean_export("Lake.getTryCache._redArg._lam_0", boxed)]
pub fn get_try_cache_lam_0(env: &Obj) -> u8 {
    (env.ctor().expect("an Env").u8(0) == 0) as u8
}

/// `Lake.getPkgUrlMap`: `(·.pkgUrlMap) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getPkgUrlMap", erased = [0], red_arg(x1, x2))]
pub fn get_pkg_url_map(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, pkg_url_map_pap().into_obj(), read)
}

/// `Lake.getPkgUrlMap._redArg._lam_0`: `Env.pkgUrlMap` (field 5).
#[lean_obj::lean_export("Lake.getPkgUrlMap._redArg._lam_0", boxed)]
pub fn get_pkg_url_map_lam_0(env: &Obj) -> Obj {
    field(env, 5)
}

/// `Lake.getElanToolchain`: `(·.toolchain) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getElanToolchain", erased = [0], red_arg(x1, x2))]
pub fn get_elan_toolchain(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, elan_toolchain_pap().into_obj(), read)
}

/// `Lake.getElanToolchain._redArg._lam_0`: `Env.toolchain` (field 19).
#[lean_obj::lean_export("Lake.getElanToolchain._redArg._lam_0", boxed)]
pub fn get_elan_toolchain_lam_0(env: &Obj) -> Obj {
    field(env, 19)
}

/// `Lake.getEnvLeanPath`: `(·.leanPath) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getEnvLeanPath", erased = [0], red_arg(x1, x2))]
pub fn get_env_lean_path(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, env_lean_path_pap().into_obj(), read)
}

/// `Lake.getEnvLeanSrcPath`: `(·.leanSrcPath) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getEnvLeanSrcPath", erased = [0], red_arg(x1, x2))]
pub fn get_env_lean_src_path(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, env_lean_src_path_pap().into_obj(), read)
}

/// `Lake.getEnvSharedLibPath`: `(·.sharedLibPath) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getEnvSharedLibPath", erased = [0], red_arg(x1, x2))]
pub fn get_env_shared_lib_path(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, env_shared_lib_path_pap().into_obj(), read)
}

/// `Lake.getElanInstall?`: `(·.elan?) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getElanInstall?", erased = [0], red_arg(x1, x2))]
pub fn get_elan_install_q(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, elan_install_pap().into_obj(), read)
}

/// `Lake.getElanInstall?._redArg._lam_0`: `Env.elan?` (field 2).
#[lean_obj::lean_export("Lake.getElanInstall?._redArg._lam_0", boxed)]
pub fn get_elan_install_q_lam_0(env: &Obj) -> Obj {
    field(env, 2)
}

/// `Lake.getElanHome?`: `(·.map (·.home)) <$> getElanInstall?`.
#[lean_obj::lean_export("Lake.getElanHome?", erased = [0], red_arg(x1, x2))]
pub fn get_elan_home_q(read: Obj, functor: Functor<Obj>) -> Obj {
    let install = fmap(&functor, elan_install_pap().into_obj(), read);
    fmap(&functor, elan_home_pap().into_obj(), install)
}

/// `Lake.getElanHome?._redArg._lam_0`: `(·.map (·.home))`.
#[lean_obj::lean_export("Lake.getElanHome?._redArg._lam_0")]
pub fn get_elan_home_q_lam_0(install: Obj) -> Obj {
    match install.ctor() {
        Some(c) => Obj::new_ctor(1, [field(c.field(0), 0)], 0).finish(),
        None => Obj::boxed(0),
    }
}

/// `Lake.getElan?`: `(·.map (·.elan)) <$> getElanInstall?`.
#[lean_obj::lean_export("Lake.getElan?", erased = [0], red_arg(x1, x2))]
pub fn get_elan_q(read: Obj, functor: Functor<Obj>) -> Obj {
    let install = fmap(&functor, elan_install_pap().into_obj(), read);
    fmap(&functor, elan_pap().into_obj(), install)
}

/// `Lake.getElan?._redArg._lam_0`: `(·.map (·.elan))`.
#[lean_obj::lean_export("Lake.getElan?._redArg._lam_0")]
pub fn get_elan_q_lam_0(install: Obj) -> Obj {
    match install.ctor() {
        Some(c) => Obj::new_ctor(1, [field(c.field(0), 1)], 0).finish(),
        None => Obj::boxed(0),
    }
}

/// `Lake.getLeanInstall`: `(·.lean) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getLeanInstall", erased = [0], red_arg(x1, x2))]
pub fn get_lean_install(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, lean_install_pap().into_obj(), read)
}

/// `Lake.getLeanInstall._redArg._lam_0`: `Env.lean` (field 1).
#[lean_obj::lean_export("Lake.getLeanInstall._redArg._lam_0", boxed)]
pub fn get_lean_install_lam_0(env: &Obj) -> Obj {
    field(env, 1)
}

/// `(f) <$> getLeanInstall`.
fn on_lean_install(read: Obj, functor: Functor<Obj>, f: Closure) -> Obj {
    let install = fmap(&functor, lean_install_pap().into_obj(), read);
    fmap(&functor, f.into_obj(), install)
}

/// `(f) <$> getLakeInstall`.
fn on_lake_install(read: Obj, functor: Functor<Obj>, f: Closure) -> Obj {
    let install = fmap(&functor, lake_install_pap().into_obj(), read);
    fmap(&functor, f.into_obj(), install)
}

/// The `LeanInstall` accessors: `(·.<field>) <$> getLeanInstall` and the projection closure.
macro_rules! lean_install_getter {
    ($lean:literal, $(#[$get_lean:meta])* $get:ident, $(#[$lam_lean:meta])* $lam:ident, $pap:ident, $i:expr) => {
        #[doc = concat!("`Lake.", $lean, "`: the field of `getLeanInstall`.")]
        $(#[$get_lean])* pub fn $get(read: Obj, functor: Functor<Obj>) -> Obj {
            on_lean_install(read, functor, $pap())
        }
        #[doc = concat!("`Lake.", $lean, "._redArg._lam_0`: the `LeanInstall` field ", stringify!($i), ".")]
        $(#[$lam_lean])* pub fn $lam(install: &Obj) -> Obj {
            field(install, $i)
        }
    };
}

lean_install_getter!(
    "getLeanSysroot",
    #[lean_obj::lean_export("Lake.getLeanSysroot", erased = [0], red_arg(x1, x2))]
    get_lean_sysroot,
    #[lean_obj::lean_export("Lake.getLeanSysroot._redArg._lam_0", boxed)]
    get_lean_sysroot_lam_0,
    lean_sysroot_pap,
    0
);
lean_install_getter!(
    "getLeanSrcDir",
    #[lean_obj::lean_export("Lake.getLeanSrcDir", erased = [0], red_arg(x1, x2))]
    get_lean_src_dir,
    #[lean_obj::lean_export("Lake.getLeanSrcDir._redArg._lam_0", boxed)]
    get_lean_src_dir_lam_0,
    lean_src_dir_pap,
    2
);
lean_install_getter!(
    "getLeanLibDir",
    #[lean_obj::lean_export("Lake.getLeanLibDir", erased = [0], red_arg(x1, x2))]
    get_lean_lib_dir,
    #[lean_obj::lean_export("Lake.getLeanLibDir._redArg._lam_0", boxed)]
    get_lean_lib_dir_lam_0,
    lean_lib_dir_pap,
    3
);
lean_install_getter!(
    "getLeanIncludeDir",
    #[lean_obj::lean_export("Lake.getLeanIncludeDir", erased = [0], red_arg(x1, x2))]
    get_lean_include_dir,
    #[lean_obj::lean_export("Lake.getLeanIncludeDir._redArg._lam_0", boxed)]
    get_lean_include_dir_lam_0,
    lean_include_dir_pap,
    4
);
lean_install_getter!(
    "getLeanSystemLibDir",
    #[lean_obj::lean_export("Lake.getLeanSystemLibDir", erased = [0], red_arg(x1, x2))]
    get_lean_system_lib_dir,
    #[lean_obj::lean_export("Lake.getLeanSystemLibDir._redArg._lam_0", boxed)]
    get_lean_system_lib_dir_lam_0,
    lean_system_lib_dir_pap,
    5
);
lean_install_getter!(
    "getLean",
    #[lean_obj::lean_export("Lake.getLean", erased = [0], red_arg(x1, x2))]
    get_lean,
    #[lean_obj::lean_export("Lake.getLean._redArg._lam_0", boxed)]
    get_lean_lam_0,
    lean_pap,
    7
);
lean_install_getter!(
    "getLeanir",
    #[lean_obj::lean_export("Lake.getLeanir", erased = [0], red_arg(x1, x2))]
    get_leanir,
    #[lean_obj::lean_export("Lake.getLeanir._redArg._lam_0", boxed)]
    get_leanir_lam_0,
    leanir_pap,
    8
);
lean_install_getter!(
    "getLeanc",
    #[lean_obj::lean_export("Lake.getLeanc", erased = [0], red_arg(x1, x2))]
    get_leanc,
    #[lean_obj::lean_export("Lake.getLeanc._redArg._lam_0", boxed)]
    get_leanc_lam_0,
    leanc_pap,
    9
);
lean_install_getter!(
    "getLeantar",
    #[lean_obj::lean_export("Lake.getLeantar", erased = [0], red_arg(x1, x2))]
    get_leantar,
    #[lean_obj::lean_export("Lake.getLeantar._redArg._lam_0", boxed)]
    get_leantar_lam_0,
    leantar_pap,
    10
);
lean_install_getter!(
    "getLeanSharedDynlibs",
    #[lean_obj::lean_export("Lake.getLeanSharedDynlibs", erased = [0], red_arg(x1, x2))]
    get_lean_shared_dynlibs,
    #[lean_obj::lean_export("Lake.getLeanSharedDynlibs._redArg._lam_0", boxed)]
    get_lean_shared_dynlibs_lam_0,
    lean_shared_dynlibs_pap,
    11
);
lean_install_getter!(
    "getLeanSharedDynlib",
    #[lean_obj::lean_export("Lake.getLeanSharedDynlib", erased = [0], red_arg(x1, x2))]
    get_lean_shared_dynlib,
    #[lean_obj::lean_export("Lake.getLeanSharedDynlib._redArg._lam_0", boxed)]
    get_lean_shared_dynlib_lam_0,
    lean_shared_dynlib_pap,
    12
);
lean_install_getter!(
    "getLeanAr",
    #[lean_obj::lean_export("Lake.getLeanAr", erased = [0], red_arg(x1, x2))]
    get_lean_ar,
    #[lean_obj::lean_export("Lake.getLeanAr._redArg._lam_0", boxed)]
    get_lean_ar_lam_0,
    lean_ar_pap,
    13
);
lean_install_getter!(
    "getLeanCc",
    #[lean_obj::lean_export("Lake.getLeanCc", erased = [0], red_arg(x1, x2))]
    get_lean_cc,
    #[lean_obj::lean_export("Lake.getLeanCc._redArg._lam_0", boxed)]
    get_lean_cc_lam_0,
    lean_cc_pap,
    14
);
lean_install_getter!(
    "getLeanLinkSharedFlags",
    #[lean_obj::lean_export("Lake.getLeanLinkSharedFlags", erased = [0], red_arg(x1, x2))]
    get_lean_link_shared_flags,
    #[lean_obj::lean_export("Lake.getLeanLinkSharedFlags._redArg._lam_0", boxed)]
    get_lean_link_shared_flags_lam_0,
    lean_link_shared_flags_pap,
    20
);

/// `Lake.getLeanSharedLib`: `(·.sharedLib) <$> getLeanInstall`.
#[lean_obj::lean_export("Lake.getLeanSharedLib", erased = [0], red_arg(x1, x2))]
pub fn get_lean_shared_lib(read: Obj, functor: Functor<Obj>) -> Obj {
    on_lean_install(read, functor, lean_shared_lib_pap())
}

/// `Lake.getLeanSharedLib._redArg._lam_0`: `LeanInstall.sharedLib` (the shared dynlib's path).
#[lean_obj::lean_export("Lake.getLeanSharedLib._redArg._lam_0", boxed)]
pub fn get_lean_shared_lib_lam_0(install: &Obj) -> Obj {
    field(&field(install, 12), 0)
}

/// `Lake.getLeanCc?`: `(·.leanCc?) <$> getLeanInstall`.
#[lean_obj::lean_export("Lake.getLeanCc?", erased = [0], red_arg(x1, x2))]
pub fn get_lean_cc_q(read: Obj, functor: Functor<Obj>) -> Obj {
    on_lean_install(read, functor, lean_cc_q_pap())
}

/// `Lake.getLakeInstall`: `(·.lake) <$> getLakeEnv`.
#[lean_obj::lean_export("Lake.getLakeInstall", erased = [0], red_arg(x1, x2))]
pub fn get_lake_install(read: Obj, functor: Functor<Obj>) -> Obj {
    fmap(&functor, lake_install_pap().into_obj(), read)
}

/// `Lake.getLakeInstall._redArg._lam_0`: `Env.lake` (field 0).
#[lean_obj::lean_export("Lake.getLakeInstall._redArg._lam_0", boxed)]
pub fn get_lake_install_lam_0(env: &Obj) -> Obj {
    field(env, 0)
}

/// The `LakeInstall` accessors: `(·.<field>) <$> getLakeInstall` and the projection closure.
macro_rules! lake_install_getter {
    ($lean:literal, $(#[$get_lean:meta])* $get:ident, $(#[$lam_lean:meta])* $lam:ident, $pap:ident, $i:expr) => {
        #[doc = concat!("`Lake.", $lean, "`: the field of `getLakeInstall`.")]
        $(#[$get_lean])* pub fn $get(read: Obj, functor: Functor<Obj>) -> Obj {
            on_lake_install(read, functor, $pap())
        }
        #[doc = concat!("`Lake.", $lean, "._redArg._lam_0`: the `LakeInstall` field ", stringify!($i), ".")]
        $(#[$lam_lean])* pub fn $lam(install: &Obj) -> Obj {
            field(install, $i)
        }
    };
}

lake_install_getter!(
    "getLakeHome",
    #[lean_obj::lean_export("Lake.getLakeHome", erased = [0], red_arg(x1, x2))]
    get_lake_home,
    #[lean_obj::lean_export("Lake.getLakeHome._redArg._lam_0", boxed)]
    get_lake_home_lam_0,
    lake_home_pap,
    0
);
lake_install_getter!(
    "getLakeSrcDir",
    #[lean_obj::lean_export("Lake.getLakeSrcDir", erased = [0], red_arg(x1, x2))]
    get_lake_src_dir,
    #[lean_obj::lean_export("Lake.getLakeSrcDir._redArg._lam_0", boxed)]
    get_lake_src_dir_lam_0,
    lake_src_dir_pap,
    1
);
lake_install_getter!(
    "getLakeLibDir",
    #[lean_obj::lean_export("Lake.getLakeLibDir", erased = [0], red_arg(x1, x2))]
    get_lake_lib_dir,
    #[lean_obj::lean_export("Lake.getLakeLibDir._redArg._lam_0", boxed)]
    get_lake_lib_dir_lam_0,
    lake_lib_dir_pap,
    3
);
lake_install_getter!(
    "getLakeSharedDynlib",
    #[lean_obj::lean_export("Lake.getLakeSharedDynlib", erased = [0], red_arg(x1, x2))]
    get_lake_shared_dynlib,
    #[lean_obj::lean_export("Lake.getLakeSharedDynlib._redArg._lam_0", boxed)]
    get_lake_shared_dynlib_lam_0,
    lake_shared_dynlib_pap,
    4
);
lake_install_getter!(
    "getLake",
    #[lean_obj::lean_export("Lake.getLake", erased = [0], red_arg(x1, x2))]
    get_lake,
    #[lean_obj::lean_export("Lake.getLake._redArg._lam_0", boxed)]
    get_lake_lam_0,
    lake_pap,
    5
);
