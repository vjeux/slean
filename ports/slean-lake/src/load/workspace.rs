//! Port of Lake's `Lake.Load.Workspace` (`src/lake/Lake/Load/Workspace.lean`): loading a
//! workspace, its root package's configuration then (`loadWorkspace`) its dependencies, and
//! updating its manifest. Layouts as in [`super::resolve`]; a `LogIO` result is an `EResult`
//! (0 `ok a log`, 1 `error pos log`). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use super::resolve::{Logger, add_facet_decls, field, opt, with_field};
use crate::util::elog::parts;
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
        let (lake_config, log) = parts(load_lake_config(lake_env.clone(), log))?;
        // `{config with pkgIdx := 0}`.
        let config = with_field(&config, 3, Nat::from_u64(0).into_obj());
        let (config, log) = parts(resolve_config_file(LString::new("[root]"), config, log))?;
        let (file_cfg, log) = parts(load_config_file(config.clone(), Obj::boxed(0), log))?;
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
/// or updated when `updateDeps` is set or there is no manifest. spec 031 FR113: loaded natively
/// when Lake's load would only read it (`super::native`), else by Lake's load below. Under
/// `SLEAN_DEBUG=lake-catalog-check` (spec 031 FR114) both run, Lake's for the result, and the two
/// workspaces' catalogs and logs are compared: one line on standard error says whether they
/// match, or why the native load fell back.
#[lean_obj::lean_export("Lake.loadWorkspace", io, boxed)]
pub fn load_workspace(config: Obj, logger: &Obj) -> Result<Obj, Obj> {
    let ws = loaded(config, logger)?;
    // spec 031 FR18: before anything is built in one of them
    for p in crate::config::workspace::packages(&ws).iter() {
        use lean_types::init::system::file_path::FilePathApi;
        let dir = crate::config::package::build_dir(p.clone());
        let dir = std::path::PathBuf::from(dir.to_string().as_str());
        if let Err(e) = crate::build::archive::bring_up_to_date(&dir) {
            let what = "removing what an older slean left of a downloaded build's native code";
            let said = format!("{}: {what}: {e}", dir.display());
            let failed: Result<Obj, ()> = Logger(logger).error(&said);
            return failed.map_err(|()| Obj::boxed(0));
        }
    }
    Ok(ws)
}

/// [`load_workspace`], but for what its packages' build directories hold.
fn loaded(config: Obj, logger: &Obj) -> Result<Obj, Obj> {
    let check = slean_base::debug("lake-catalog-check");
    match super::native::load(&config) {
        Ok(native) if !check => {
            slean_base::logln!(
                "lake-load",
                "native: {} packages",
                super::resolve::ws_size(&native.ws)
            );
            for i in &native.inputs {
                slean_base::logln!("lake-load", "input {i}");
            }
            let lg = Logger(logger);
            for e in native.log {
                lg.entry(e);
            }
            Ok(native.ws)
        }
        Ok(native) => catalog_check(native, config, logger),
        Err(why) => {
            slean_base::logln!("lake-load", "fell back: {why}");
            if check {
                eprintln!(
                    "slean lake-catalog-check: fell back ({}): {why}",
                    why.kind()
                );
            }
            lake_load_workspace(config, logger)
        }
    }
}

/// spec 031 FR114: Lake's load of `config` beside the native one's result, their catalogs and
/// logs compared; Lake's workspace is the result.
fn catalog_check(native: super::native::Loaded, config: Obj, logger: &Obj) -> Result<Obj, Obj> {
    use slean_base::sync::{Arc, Mutex};
    let entries: Arc<Mutex<Vec<(u8, String)>>> = Arc::default();
    let recorded = entries.clone();
    let real = lean_obj::Shared::new(logger.clone());
    // `logEntry e`, recorded, then the real logger's.
    let recording = lean_obj::closure::Closure::from_fn(2, move |a: Vec<Obj>| {
        if let Some(c) = a[0].ctor() {
            let msg = LString::cast_ref(c.field(0)).as_str().to_string();
            recorded.lock().unwrap().push((c.u8(0), msg));
        }
        let f = lean_obj::closure::Closure::from_obj(real.get().clone());
        f.into_apply2(a[0].clone(), a[1].clone())
    })
    .into_obj();
    let r = lake_load_workspace(config, &recording);
    let lake_log = entries.lock().unwrap().clone();
    let native_log: Vec<(u8, String)> = native
        .log
        .iter()
        .filter_map(|e| {
            let c = e.ctor()?;
            Some((c.u8(0), LString::cast_ref(c.field(0)).as_str().to_string()))
        })
        .collect();
    let a = super::catalog::project(&native.ws);
    let verdict = match &r {
        Err(_) => "differs: Lake's load failed".to_string(),
        Ok(ws) => {
            let b = super::catalog::project(ws);
            if let Some(d) = a.first_difference(&b) {
                format!("differs: catalog {d}")
            } else if native_log != lake_log {
                format!("differs: log\n  native: {native_log:?}\n  lake:   {lake_log:?}")
            } else {
                format!(
                    "matched: {} packages, {} modules",
                    a.packages(),
                    a.modules()
                )
            }
        }
    };
    for l in &a.lines {
        slean_base::logln!("lake-load", "catalog {l}");
    }
    eprintln!("slean lake-catalog-check: {verdict}");
    r
}

/// Lake's own `loadWorkspace config` (`src/lake/Lake/Load/Workspace.lean`).
fn lake_load_workspace(config: Obj, logger: &Obj) -> Result<Obj, Obj> {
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
