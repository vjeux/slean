//! Port of Lake's `Lake.Load.Package` (`src/lake/Lake/Load/Package.lean`): building a package
//! from its load configuration and configuration file, and finding that file. Loading
//! (`loadPackage`, which also sets Lean's search path) and the configuration languages' loaders
//! are the original's. Lake code is not under a heartbeat budget.
//!
//! A `LoadConfig` holds `lakeEnv`, `lakeArgs?`, `wsDir`, `pkgIdx`, `pkgName`, `relPkgDir`,
//! `pkgDir`, `relConfigFile`, `configFile`, `configLang?`, `relManifestFile`, `packageOverrides`,
//! `lakeOpts`, `leanOpts`, `scope`, `remoteUrl` (fields 0–15) and the `reconfigure`,
//! `updateDeps`, `updateToolchain` bytes; a `LakefileConfig` holds the package declaration (0;
//! `baseName`, `keyName`, `origName`, `config`), `depConfigs` (1), `targetDecls` (3),
//! `targetDeclMap` (4), `defaultTargets` (5), `cacheServices` (6, v4.37), `scripts` (7),
//! `defaultScripts` (8), `postUpdateHooks` (9), `testDriver` (10) and `lintDriver` (11).
//! `ConfigLang`: 0 `lean`, 1 `toml`.

#![forbid(unsafe_code)]

use crate::config::module::{add_extension, file_name, join};
use crate::util::elog::{Failed, INFO, Log};
use crate::util::io::{resolve_path, resolve_path_q};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

lean_obj::import! {
    /// `Lake.loadLeanConfig`
    fn load_lean_config(cfg0: Obj, a1: Obj) -> Obj = "l_Lake_loadLeanConfig";
    /// `Lake.loadTomlConfig`
    fn load_toml_config(cfg0: Obj, a1: Obj) -> Obj = "l_Lake_loadTomlConfig";
    /// `Lake.defaultBuildArchive`
    fn default_build_archive(name0: lean_types::init::prelude::Name) -> LString = "l_Lake_defaultBuildArchive";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn s(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `FilePath.extension`: the file name's text after its last `.`, unless that is its start.
fn extension(p: &str) -> Option<&str> {
    let name = file_name(p)?;
    match name.rfind('.') {
        Some(0) | None => None,
        Some(i) => Some(&name[i + 1..]),
    }
}

/// `Lake.mkPackage loadCfg fileCfg wsIdx` (v4.37: with the configuration file's `cacheServices`,
/// the package's field 18).
#[lean_obj::lean_export("Lake.mkPackage", boxed)]
pub fn mk_package(load_cfg: &Obj, file_cfg: Obj, ws_idx: Nat) -> Obj {
    let decl = field(&file_cfg, 0);
    let config = field(decl, 3);
    // `buildArchive`: the configured one, else `defaultBuildArchive baseName`.
    let archive = match LOption::<LString>::cast_ref(field(config, 11)).get() {
        Some(n) => n.clone().into_obj(),
        None => {
            let base = lean_types::init::prelude::Name::cast_ref(field(decl, 0)).clone();
            default_build_archive(base).into_obj()
        }
    };
    let empty = || LArray::<Obj>::new().into_obj();
    let (l, f) = (
        |i| field(load_cfg, i).clone(),
        |i| field(&file_cfg, i).clone(),
    );
    let fields = [
        ws_idx.into_obj(),
        field(decl, 0).clone(),
        field(decl, 1).clone(),
        field(decl, 2).clone(),
        l(6),
        l(5),
        config.clone(),
        l(8),
        l(7),
        l(10),
        l(14),
        l(15),
        f(1),
        empty(),
        empty(),
        f(3),
        f(4),
        f(5),
        f(6),
        f(7),
        f(8),
        f(9),
        archive,
        f(10),
        f(11),
    ];
    Obj::new_ctor(0, fields, 0).finish()
}

fn exists(p: &str) -> bool {
    slean_init::system::init::system::io::path_exists(&path(p))
}

/// `Lake.configFileExists cfgFile`: the file, or without an extension the `.lean` or `.toml` one.
#[lean_obj::lean_export("Lake.configFileExists", world, boxed)]
pub fn config_file_exists(cfg_file: FilePath) -> bool {
    let f = s(&cfg_file);
    if extension(&f).is_some() {
        exists(&f)
    } else {
        exists(&add_extension(&f, "lean")) || exists(&add_extension(&f, "toml"))
    }
}

/// `Lake.realConfigFile cfgFile`: its resolved path (without an extension, the `.lean` one,
/// else the `.toml` one).
#[lean_obj::lean_export("Lake.realConfigFile", world, boxed)]
pub fn real_config_file(cfg_file: FilePath) -> FilePath {
    let f = s(&cfg_file);
    if extension(&f).is_some() {
        return resolve_path(cfg_file);
    }
    match resolve_path_q(path(&add_extension(&f, "lean"))).get() {
        Some(p) => p.clone(),
        None => resolve_path(path(&add_extension(&f, "toml"))),
    }
}

/// `{cfg with configFile, relConfigFile?, configLang? := some lang}`.
fn with_config(cfg: &Obj, file: FilePath, rel: Option<String>, lang: Option<u8>) -> Obj {
    let c = cfg.ctor().expect("a LoadConfig");
    let mut fields: [Obj; 16] = std::array::from_fn(|i| c.field(i).clone());
    fields[8] = file.into_obj();
    if let Some(rel) = rel {
        fields[7] = path(&rel).into_obj();
    }
    if let Some(lang) = lang {
        fields[9] = LOption::some(Obj::boxed(lang as usize)).into_obj();
    }
    let (b0, b1, b2) = (c.u8(0), c.u8(1), c.u8(2));
    Obj::new_ctor(0, fields, 3)
        .u8(0, b0)
        .u8(1, b1)
        .u8(2, b2)
        .finish()
}

fn resolve_in(log: &mut Log, name: &str, cfg: &Obj) -> Result<Obj, Failed> {
    let config_file = FilePath::cast_ref(field(cfg, 8));
    let not_found = |log: &mut Log| {
        log.error(&format!(
            "{name}: configuration file not found: {}",
            s(config_file)
        ))
    };
    if LOption::<Obj>::cast_ref(field(cfg, 9)).get().is_some() {
        let Some(file) = resolve_path_q(config_file.clone()).get().cloned() else {
            return Err(not_found(log));
        };
        return Ok(with_config(cfg, file, None, None));
    }
    let rel = s(FilePath::cast_ref(field(cfg, 7)));
    if let Some(ext) = extension(&rel) {
        let Some(file) = resolve_path_q(config_file.clone()).get().cloned() else {
            return Err(not_found(log));
        };
        return match ext {
            "lean" => Ok(with_config(cfg, file, None, Some(0))),
            "toml" => Ok(with_config(cfg, file, None, Some(1))),
            _ => Err(log.error(&format!(
                "{name}: configuration has unsupported file extension: {}",
                s(&file)
            ))),
        };
    }
    let (rel_lean, rel_toml) = (add_extension(&rel, "lean"), add_extension(&rel, "toml"));
    let pkg_dir = s(FilePath::cast_ref(field(cfg, 6)));
    let (lean_file, toml_file) = (join(&pkg_dir, &rel_lean), join(&pkg_dir, &rel_toml));
    if let Some(file) = resolve_path_q(path(&lean_file)).get().cloned() {
        if exists(&toml_file) {
            log.push(
                INFO,
                &format!("{name}: {rel_lean} and {rel_toml} are both present; using {rel_lean}"),
            );
        }
        return Ok(with_config(cfg, file, Some(rel_lean), Some(0)));
    }
    if let Some(file) = resolve_path_q(path(&toml_file)).get().cloned() {
        return Ok(with_config(cfg, file, Some(rel_toml), Some(1)));
    }
    Err(log.error(&format!(
        "{name}: no configuration file with a supported extension:\n{lean_file}\n{toml_file}"
    )))
}

/// `Lake.resolveConfigFile name cfg`: the configuration file (and its language) of the load
/// configuration.
#[lean_obj::lean_export("Lake.resolveConfigFile", world, boxed)]
pub fn resolve_config_file(name: LString, cfg: Obj, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = resolve_in(&mut log, name.as_str(), &cfg);
    log.finish(r)
}

/// `Lake.loadConfigFile cfg h`: the configuration language's loader.
#[lean_obj::lean_export("Lake.loadConfigFile", erased = [1], world, boxed, red_arg(x0, x2, void), red_arg_boxed)]
pub fn load_config_file(cfg: Obj, log: Obj) -> Obj {
    let lang = LOption::<Obj>::cast_ref(field(&cfg, 9))
        .get()
        .and_then(Obj::unbox)
        .unwrap_or(0);
    if lang == 0 {
        load_lean_config(cfg, log)
    } else {
        load_toml_config(cfg, log)
    }
}

lean_obj::import! {
    /// `Lake.resolveConfigFile` (LogIO), through its symbol (the port or the original)
    fn resolve_config_file_sym(name: LString, cfg: Obj, log: Obj) -> Obj = "l_Lake_resolveConfigFile";
    /// `Lake.loadConfigFile` (LogIO), through its symbol
    fn load_config_file_sym(cfg: Obj, h: Obj, log: Obj) -> Obj = "l_Lake_loadConfigFile";
    /// `Lake.mkPackage`, through its symbol
    fn mk_package_sym(load_cfg: &Obj, file_cfg: Obj, ws_idx: Obj) -> Obj = "l_Lake_mkPackage";
}

/// `Lake.loadPackage cfg` (oracle's port): the package alone, without its dependencies, a
/// `LogIO` computation (an `EResult`: 0 `ok a log`, 1 `error pos log`).
#[lean_obj::lean_export("Lake.loadPackage", world, boxed)]
pub fn load_package(cfg: Obj, log: Obj) -> Obj {
    crate::load::workspace::set_search_path(&cfg);
    let r = resolve_config_file_sym(LString::new("[root]"), cfg, log);
    let Some((cfg, log)) = ok_parts(&r) else {
        return r;
    };
    let r = load_config_file_sym(cfg.clone(), Obj::boxed(0), log);
    let Some((file_cfg, log)) = ok_parts(&r) else {
        return r;
    };
    let pkg = mk_package_sym(&cfg, file_cfg, Nat::from_u64(0).into_obj());
    Obj::new_ctor(0, [pkg, log], 0).finish()
}

/// An `EResult`'s value and log when it is `ok`.
fn ok_parts(r: &Obj) -> Option<(Obj, Obj)> {
    let c = r.ctor()?;
    (c.tag() == 0).then(|| (c.field(0).clone(), c.field(1).clone()))
}
