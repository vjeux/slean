//! Port of Lake's `Lake.Load.Workspace` (`src/lake/Lake/Load/Workspace.lean`): loading a
//! workspace, its root package's configuration then (`loadWorkspace`) its dependencies, and
//! updating its manifest. Layouts as in [`super::resolve`]; a `LogIO` result is an `EResult`
//! (0 `ok a log`, 1 `error pos log`). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use super::resolve::{Logger, add_facet_decls, field, opt, with_field};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean_std::data::tree_set::basic::TreeSet;

lean_obj::import! {
    /// `Lake.loadLakeConfig` (LogIO)
    fn load_lake_config(lake_env: Obj, log: Obj) -> Obj = "l_Lake_loadLakeConfig";
    /// `Lake.resolveConfigFile` (LogIO)
    fn resolve_config_file(name: LString, cfg: Obj, log: Obj) -> Obj = "l_Lake_resolveConfigFile";
    /// `Lake.loadConfigFile` (LogIO)
    fn load_config_file(cfg: Obj, h: Obj, log: Obj) -> Obj = "l_Lake_loadConfigFile";
    /// `Lake.mkPackage`
    fn mk_package(load_cfg: &Obj, file_cfg: Obj, ws_idx: Obj) -> Obj = "l_Lake_mkPackage";
    /// `Lake.computeLakeCache`
    fn compute_lake_cache(pkg: Obj, lake_env: &Obj) -> Obj = "l_Lake_computeLakeCache";
    /// `Lake.Env.leanSearchPath`
    fn lean_search_path(env: &Obj) -> Obj = "l_Lake_Env_leanSearchPath";
    /// `Lake.Manifest.load?`
    fn manifest_load_q(file: FilePath) -> Result<Obj, IoError> = "l_Lake_Manifest_load_x3f";
    /// `Lake.Workspace.manifestFile`
    fn ws_manifest_file(ws: &Obj) -> FilePath = "l_Lake_Workspace_manifestFile";
    /// `Lake.DNameMap.empty`
    fn dname_map_empty(e: Obj) -> Obj = "l_Lake_DNameMap_empty";
    /// `Lean.NameMap.insert`
    fn name_map_insert(e: Obj, m: Obj, k: Name, v: Obj) -> Obj = "l_Lean_NameMap_insert";
    /// `ST.Prim.Ref.swap`
    fn st_ref_swap(r: &Obj, a: Obj) -> Obj = "lean_st_ref_swap";
}

lean_obj::global! {
    /// `Lean.searchPathRef`
    pub static SEARCH_PATH_REF: Obj = "l_Lean_searchPathRef";
    /// `Lake.initFacetConfigs`
    pub static INIT_FACET_CONFIGS: Obj = "l_Lake_initFacetConfigs";
}

/// A `LogIO` computation's next step: the value and the log, or the failure (an `EResult`).
fn step(r: Obj) -> Result<(Obj, Obj), Obj> {
    let c = r.ctor().expect("an EResult");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

fn ok(v: Obj, log: Obj) -> Obj {
    Obj::new_ctor(0, [v, log], 0).finish()
}

/// `Lean.searchPathRef.set cfg.lakeEnv.leanSearchPath`.
pub(crate) fn set_search_path(cfg: &Obj) {
    let sp = lean_search_path(field(cfg, 0));
    let _ = st_ref_swap(SEARCH_PATH_REF.get(), sp);
}

/// `Lake.loadWorkspaceRoot config`: the workspace of the root package alone (its configuration
/// file elaborated, dependencies not resolved), a `LogIO` computation.
#[lean_obj::lean_export("Lake.loadWorkspaceRoot", world, boxed)]
pub fn load_workspace_root(config: Obj, log: Obj) -> Obj {
    let r = (|| -> Result<Obj, Obj> {
        set_search_path(&config);
        let lake_env = field(&config, 0).clone();
        let (lake_config, log) = step(load_lake_config(lake_env.clone(), log))?;
        // `{config with pkgIdx := 0}`.
        let config = with_field(&config, 3, Nat::from_u64(0).into_obj());
        let (config, log) = step(resolve_config_file(LString::new("[root]"), config, log))?;
        let (file_cfg, log) = step(load_config_file(config.clone(), Obj::boxed(0), log))?;
        let facet_decls = field(&file_cfg, 2).clone();
        let root = mk_package(&config, file_cfg, Nat::from_u64(0).into_obj());
        let lake_cache = compute_lake_cache(root.clone(), &lake_env);
        let package_map = name_map_insert(
            Obj::boxed(0),
            dname_map_empty(Obj::boxed(0)),
            Name::cast_ref(field(&root, 2)).clone(),
            root.clone(),
        );
        let ws = Obj::new_ctor(
            0,
            [
                lake_env,
                lake_config,
                lake_cache,
                field(&config, 1).clone(),
                LArray::from_vec(vec![root]).into_obj(),
                package_map,
                INIT_FACET_CONFIGS.get().clone(),
            ],
            0,
        )
        .finish();
        // `fileCfg.facetDecls.foldl (·.insert ·.config) initFacetConfigs`.
        let ws = add_facet_decls(LArray::<Obj>::cast_ref(&facet_decls), ws);
        Ok(ok(ws, log))
    })();
    match r {
        Ok(v) | Err(v) => v,
    }
}

/// `loadWorkspaceRoot config` lifted into `LoggerIO` (`ELogT.replayLog`).
fn root_lio(lg: &Logger, config: Obj) -> Result<Obj, ()> {
    lg.replay(load_workspace_root(config, LArray::<Obj>::new().into_obj()))
}

/// `Lake.loadWorkspace config`: the workspace with its dependencies resolved, from the manifest,
/// or updated when `updateDeps` is set or there is no manifest.
#[lean_obj::lean_export("Lake.loadWorkspace", io, boxed)]
pub fn load_workspace(config: Obj, logger: &Obj) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let c = config.ctor().expect("a LoadConfig");
    let (reconfigure, update_deps, update_toolchain) = (c.u8(0) != 0, c.u8(1) != 0, c.u8(2) != 0);
    let lean_opts = Options::from_obj(c.field(13).clone());
    let overrides = LArray::<Obj>::cast_ref(c.field(11)).clone();
    let r = (|| -> Result<Obj, ()> {
        let ws = root_lio(&lg, config.clone())?;
        let update = |ws: Obj| {
            lg.ret(super::resolve::update_and_materialize(
                ws,
                &TreeSet::from_obj(dname_map_empty(Obj::boxed(0))),
                lean_opts.clone(),
                update_toolchain,
                lg.0,
            ))
        };
        if update_deps {
            return update(ws);
        }
        match opt(&lg.io(manifest_load_q(ws_manifest_file(&ws)))?) {
            Some(manifest) => lg.ret(super::resolve::materialize_deps(
                ws,
                manifest.clone(),
                lean_opts.clone(),
                reconfigure,
                &overrides,
                lg.0,
            )),
            None => update(ws),
        }
    })();
    r.map_err(|()| Obj::boxed(0))
}

/// `Lake.updateManifest config toUpdate`: the manifest updated (see `updateAndMaterialize`).
#[lean_obj::lean_export("Lake.updateManifest", io, boxed, types(ret = "()"))]
pub fn update_manifest(config: Obj, to_update: &TreeSet<Name>, logger: &Obj) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let c = config.ctor().expect("a LoadConfig");
    let update_toolchain = c.u8(2) != 0;
    let lean_opts = Options::from_obj(c.field(13).clone());
    let r = (|| -> Result<Obj, ()> {
        let ws = root_lio(&lg, config.clone())?;
        lg.ret(super::resolve::update_and_materialize(
            ws,
            to_update,
            lean_opts,
            update_toolchain,
            lg.0,
        ))?;
        Ok(Obj::boxed(0))
    })();
    r.map_err(|()| Obj::boxed(0))
}
