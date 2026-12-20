//! Port of Lake's `Lake.Config.Env` (`src/lake/Lake/Config/Env.lean`): the user's home and cache
//! directories. `Env.compute`, which assembles the whole environment structure, and the rest of
//! the module are the original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn get_env(var: &str) -> std::option::Option<String> {
    lean_types::externs::init::system::io::get_env(&LString::new(var))
        .get()
        .map(|s| s.as_str().to_string())
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `p / sub` (`mkFilePath [p, sub]`).
fn join(p: &str, sub: &str) -> String {
    format!("{p}/{sub}")
}

fn user_home() -> std::option::Option<String> {
    if cfg!(windows) {
        let drive = get_env("HOMEDRIVE")?;
        let home = get_env("HOMEPATH")?;
        Some(format!("{drive}{home}"))
    } else {
        get_env("HOME")
    }
}

/// `Lake.getUserHome?`: `HOME` (`HOMEDRIVE` and `HOMEPATH` on Windows).
#[lean_obj::lean_export("Lake.getUserHome?", world, boxed)]
pub fn get_user_home_q() -> LOption<FilePath> {
    LOption::from_option(user_home().map(|h| path(&h)))
}

fn system_cache_home(user_home: std::option::Option<String>) -> std::option::Option<String> {
    get_env("XDG_CACHE_HOME").or_else(|| user_home.map(|h| join(&h, ".cache")))
}

/// `Lake.getSystemCacheHomeAux?`: `XDG_CACHE_HOME`, else `userHome / ".cache"`.
#[lean_obj::lean_export("_private.Lake.Config.Env.0.Lake.getSystemCacheHomeAux?", world, boxed)]
pub fn get_system_cache_home_aux_q(user_home: LOption<FilePath>) -> LOption<FilePath> {
    let home = user_home.get().map(|h| h.to_string().as_str().to_string());
    LOption::from_option(system_cache_home(home).map(|h| path(&h)))
}

/// `Lake.getSystemCacheHome?`: `XDG_CACHE_HOME`, else the user's home's `.cache`.
#[lean_obj::lean_export("Lake.getSystemCacheHome?", world, boxed)]
pub fn get_system_cache_home_q() -> LOption<FilePath> {
    if let Some(c) = get_env("XDG_CACHE_HOME") {
        return LOption::some(path(&c));
    }
    LOption::from_option(user_home().map(|h| path(&join(&h, ".cache"))))
}

// ----- The Lake environment: its computation from the process environment, its search paths
// and the variables `lake env` sets.
//
// An `Env` holds `lake`, `lean`, `elan?`, `reservoirApiUrl`, `githashOverride`, `pkgUrlMap`,
// `enableArtifactCache?`, `restoreAllArtifacts?`, `lakeCache?`, `lakeSystemCache?`,
// `lakeConfig?`, `cacheKey?`, `cacheArtifactEndpoint?`, `cacheRevisionEndpoint?`,
// `cacheService?`, `initLeanPath`, `initLeanSrcPath`, `initSharedLibPath`, `initPath` and
// `toolchain` (fields 0–19), then the `noCache` and `noSystemCache` bytes. A `LakeInstall` holds
// `home`, `srcDir`, `binDir`, `libDir` (0–3) and `lake` (5); a `LeanInstall` `sysroot` (0),
// `githash` (1), `leanLibDir` (3), `binDir` (6), `lean` (7) and `ar` (13); an `ElanInstall`
// `home` (0) and `elan` (1). A `Cache` is its directory.

use lean_obj::{LArray, Obj, Value};
use lean_types::containers::{BoxedApi, ListApi, ProdApi};
use lean_types::{Boxed, List, Prod};

lean_obj::global! {
    /// `Lake.sharedLibPathEnvVar`
    pub static SHARED_LIB_PATH_ENV_VAR: LString = "l_Lake_sharedLibPathEnvVar";
    /// `Lean.toolchain`
    pub static LEAN_TOOLCHAIN: LString = "l_Lean_toolchain";
}

lean_obj::import! {
    /// `Lake.Env.compute.computePkgUrlMap`
    fn pkg_url_map() -> Result<Obj, LString> = "l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap";
    /// `Lake.LeanInstall.sharedLibPath`
    fn lean_shared_lib_path(self0: &Obj) -> List<FilePath> = "l_Lake_LeanInstall_sharedLibPath";
    /// `Lake.LeanInstall.leanCc?`
    fn lean_cc_q(self0: &Obj) -> LOption<LString> = "l_Lake_LeanInstall_leanCc_x3f";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn fp_str(o: &Obj) -> String {
    FilePath::cast_ref(o).to_string().as_str().to_string()
}

fn some_str(s: String) -> LOption<LString> {
    LOption::some(LString::new(&s))
}

/// `Lake.Env.computeToolchain`: `ELAN_TOOLCHAIN`, else Lean's toolchain.
#[lean_obj::lean_export("Lake.Env.computeToolchain", world, boxed)]
pub fn compute_toolchain() -> LString {
    match get_env("ELAN_TOOLCHAIN") {
        Some(t) => LString::new(&t),
        None => LEAN_TOOLCHAIN.get().clone(),
    }
}

/// `Lake.Env.computeEnvCache?`: a cache at `LAKE_CACHE_DIR` when it is set and empty (as Lake's
/// `guard` reads).
#[lean_obj::lean_export("_private.Lake.Config.Env.0.Lake.Env.computeEnvCache?", world, boxed)]
pub fn compute_env_cache_q() -> LOption<Obj> {
    match get_env("LAKE_CACHE_DIR") {
        Some(dir) if dir.is_empty() => LOption::some(path(&dir).into_obj()),
        _ => LOption::none(),
    }
}

fn cache_of_system(home: std::option::Option<String>) -> std::option::Option<Obj> {
    home.map(|h| path(&join(&h, "lake")).into_obj())
}

/// `Lake.Env.cacheOfSystem? cacheHome?`: `<cacheHome>/lake`.
#[lean_obj::lean_export("_private.Lake.Config.Env.0.Lake.Env.cacheOfSystem?")]
pub fn cache_of_system_q(home: LOption<FilePath>) -> LOption<Obj> {
    LOption::from_option(cache_of_system(
        home.get().map(|h| h.to_string().as_str().to_string()),
    ))
}

fn toolchain_cache(elan: Obj, toolchain: &LString) -> Obj {
    let dir = crate::config::install_path::toolchain_dir(toolchain, elan);
    let d = join(&join(dir.to_string().as_str(), "lake"), "cache");
    path(&d).into_obj()
}

/// `Lake.ElanInstall.lakeToolchainCache elan toolchain`: `<toolchain dir>/lake/cache`.
#[lean_obj::lean_export(
    "_private.Lake.Config.Env.0.Lake.ElanInstall.lakeToolchainCache",
    boxed
)]
pub fn lake_toolchain_cache(elan: Obj, toolchain: &LString) -> Obj {
    toolchain_cache(elan, toolchain)
}

/// `Lake.ElanInstall.lakeToolchainCache? elan toolchain`: none for an empty toolchain.
#[lean_obj::lean_export(
    "_private.Lake.Config.Env.0.Lake.ElanInstall.lakeToolchainCache?",
    boxed
)]
pub fn lake_toolchain_cache_q(elan: Obj, toolchain: &LString) -> LOption<Obj> {
    if toolchain.as_str().is_empty() {
        LOption::none()
    } else {
        LOption::some(toolchain_cache(elan, toolchain))
    }
}

fn cache_of_toolchain(elan: &LOption<Obj>, toolchain: &LString) -> std::option::Option<Obj> {
    let elan = elan.get()?;
    if toolchain.as_str().is_empty() {
        return None;
    }
    Some(toolchain_cache(elan.clone(), toolchain))
}

/// `Lake.Env.cacheOfToolchain? elan? toolchain`.
#[lean_obj::lean_export("_private.Lake.Config.Env.0.Lake.Env.cacheOfToolchain?", boxed)]
pub fn cache_of_toolchain_q(elan: LOption<Obj>, toolchain: &LString) -> LOption<Obj> {
    LOption::from_option(cache_of_toolchain(&elan, toolchain))
}

/// `Lake.Env.computeCache? elan? toolchain`: the environment's cache, else the toolchain's, else
/// the system's.
#[lean_obj::lean_export("Lake.Env.computeCache?", world, boxed)]
pub fn compute_cache_q(elan: LOption<Obj>, toolchain: &LString) -> LOption<Obj> {
    if let Some(c) = compute_env_cache_q().get() {
        return LOption::some(c.clone());
    }
    if let Some(c) = cache_of_toolchain(&elan, toolchain) {
        return LOption::some(c);
    }
    let home = get_system_cache_home_q();
    LOption::from_option(cache_of_system(
        home.get().map(|h| h.to_string().as_str().to_string()),
    ))
}

/// `normalizeUrl url`: without a trailing `/`.
fn normalize(url: &str) -> String {
    url.strip_suffix('/').unwrap_or(url).to_string()
}

/// `Lake.Env.compute.normalizeUrl`.
#[lean_obj::lean_export("_private.Lake.Config.Env.0.Lake.Env.compute.normalizeUrl")]
pub fn normalize_url(url: LString) -> LString {
    LString::new(&normalize(url.as_str()))
}

fn with_fields(env: &Obj, f: impl FnOnce(&mut [Obj; 20], &mut [u8; 2])) -> Obj {
    let c = env.ctor().expect("an Env");
    let mut fields: [Obj; 20] = std::array::from_fn(|i| c.field(i).clone());
    let mut bytes = [c.u8(0), c.u8(1)];
    f(&mut fields, &mut bytes);
    Obj::new_ctor(0, fields, 2)
        .u8(0, bytes[0])
        .u8(1, bytes[1])
        .finish()
}

fn add_cache_dirs_in(
    elan: &LOption<Obj>,
    user_home: std::option::Option<String>,
    toolchain: &LString,
    env: Obj,
) -> Obj {
    if let Some(dir) = get_env("LAKE_CACHE_DIR") {
        if dir.is_empty() {
            return with_fields(&env, |_, b| b[1] = 1);
        }
        let cache = || LOption::some(path(&dir).into_obj()).into_obj();
        return with_fields(&env, |f, _| {
            f[8] = cache();
            f[9] = cache();
        });
    }
    if let Some(cache) = cache_of_toolchain(elan, toolchain) {
        let system = cache_of_system(system_cache_home(user_home));
        return with_fields(&env, |f, _| {
            f[8] = LOption::some(cache).into_obj();
            f[9] = LOption::from_option(system).into_obj();
        });
    }
    if let Some(cache) = cache_of_system(system_cache_home(user_home)) {
        return with_fields(&env, |f, _| {
            f[8] = LOption::some(cache.clone()).into_obj();
            f[9] = LOption::some(cache).into_obj();
        });
    }
    env
}

/// `Lake.Env.compute.addCacheDirs elan? userHome? toolchain env`.
#[lean_obj::lean_export("_private.Lake.Config.Env.0.Lake.Env.compute.addCacheDirs", io, boxed)]
pub fn add_cache_dirs(
    elan: LOption<Obj>,
    user_home: LOption<FilePath>,
    toolchain: &LString,
    env: Obj,
) -> Result<Obj, LString> {
    let home = user_home.get().map(|h| h.to_string().as_str().to_string());
    Ok(add_cache_dirs_in(&elan, home, toolchain, env))
}

fn env_bool(var: &str) -> LOption<Boxed<bool>> {
    match get_env(var) {
        Some(v) => crate::config::install_path::env_to_bool_q(LString::new(&v)),
        None => LOption::none(),
    }
}

fn search_path(var: &str) -> Obj {
    crate::util::native_lib::get_search_path(&LString::new(var)).into_obj()
}

/// `Lake.Env.compute lake lean elan? noCache` (`EIO String`).
#[lean_obj::lean_export("Lake.Env.compute", io, boxed)]
pub fn compute(
    lake: Obj,
    lean: Obj,
    elan: LOption<Obj>,
    no_cache: &LOption<Boxed<bool>>,
) -> Result<Obj, LString> {
    let url_d = |var: &str, default: String| match get_env(var) {
        Some(u) => normalize(&u),
        None => default,
    };
    let base = url_d(
        "RESERVOIR_API_BASE_URL",
        "https://reservoir.lean-lang.org/api".to_string(),
    );
    let toolchain = compute_toolchain();
    let user_home = user_home();
    let pkg_urls = pkg_url_map()?;
    let api = url_d("RESERVOIR_API_URL", format!("{base}/v1"));
    let no_cache = match no_cache.get() {
        Some(b) => b.get(),
        None => env_bool("LAKE_NO_CACHE").get().is_some_and(|b| b.get()),
    };
    let lake_config = match get_env("LAKE_CONFIG") {
        Some(c) => Some(c),
        None => user_home
            .as_ref()
            .map(|h| join(&join(h, ".lake"), "config.toml")),
    };
    let trimmed = |var: &str| get_env(var).map(|v| crate::util::elog::trim_ascii(&v).to_string());
    let opt_str = |v: std::option::Option<String>| {
        LOption::from_option(v.map(|s| LString::new(&s))).into_obj()
    };
    let fields: [Obj; 20] = [
        lake,
        lean,
        elan.clone().into_obj(),
        LString::new(&api).into_obj(),
        LString::new(&get_env("LEAN_GITHASH").unwrap_or_default()).into_obj(),
        pkg_urls,
        env_bool("LAKE_ARTIFACT_CACHE").into_obj(),
        env_bool("LAKE_RESTORE_ARTIFACTS").into_obj(),
        LOption::<Obj>::none().into_obj(),
        LOption::<Obj>::none().into_obj(),
        LOption::from_option(lake_config.map(|c| path(&c))).into_obj(),
        opt_str(trimmed("LAKE_CACHE_KEY")),
        opt_str(get_env("LAKE_CACHE_ARTIFACT_ENDPOINT").map(|u| normalize(&u))),
        opt_str(get_env("LAKE_CACHE_REVISION_ENDPOINT").map(|u| normalize(&u))),
        opt_str(trimmed("LAKE_CACHE_SERVICE")),
        search_path("LEAN_PATH"),
        search_path("LEAN_SRC_PATH"),
        search_path(SHARED_LIB_PATH_ENV_VAR.get().as_str()),
        search_path("PATH"),
        toolchain.clone().into_obj(),
    ];
    let env = Obj::new_ctor(0, fields, 2)
        .u8(0, no_cache as u8)
        .u8(1, 0)
        .finish();
    Ok(add_cache_dirs_in(&elan, user_home, &toolchain, env))
}

/// `Lake.Env.cacheToolchain`: the environment's toolchain as is.
#[lean_obj::lean_export("Lake.Env.cacheToolchain", boxed)]
pub fn cache_toolchain(env: &Obj) -> Obj {
    field(env, 19).clone()
}

fn githash(env: &Obj) -> LString {
    let o = LString::cast_ref(field(env, 4));
    if o.as_str().is_empty() {
        LString::cast_ref(field(field(env, 1), 1)).clone()
    } else {
        o.clone()
    }
}

/// `Lake.Env.leanGithash`: the override, else the Lean installation's githash.
#[lean_obj::lean_export("Lake.Env.leanGithash", boxed)]
pub fn lean_githash(env: &Obj) -> LString {
    githash(env)
}

fn cons(head: &Obj, tail: List<FilePath>) -> List<FilePath> {
    List::cons(FilePath::cast_ref(head).clone(), tail)
}

fn init(env: &Obj, i: usize) -> List<FilePath> {
    List::cast_ref(field(env, i)).clone()
}

fn bin_path(env: &Obj) -> List<FilePath> {
    let (lake, lean) = (field(env, 0), field(env, 1));
    let (lake_bin, lean_bin) = (field(lake, 2), field(lean, 6));
    let rest = cons(lean_bin, init(env, 18));
    if fp_str(lake_bin) == fp_str(lean_bin) {
        rest
    } else {
        cons(lake_bin, rest)
    }
}

/// `Lake.Env.path`: Lake's and Lean's binary directories (once when the same), then `PATH`.
#[lean_obj::lean_export("Lake.Env.path", boxed)]
pub fn env_path(env: &Obj) -> List<FilePath> {
    bin_path(env)
}

fn lean_path_of(env: &Obj) -> List<FilePath> {
    cons(field(field(env, 0), 3), init(env, 15))
}

/// `Lake.Env.leanPath`: Lake's library directory, then `LEAN_PATH`.
#[lean_obj::lean_export("Lake.Env.leanPath", boxed)]
pub fn lean_path(env: &Obj) -> List<FilePath> {
    lean_path_of(env)
}

/// `Lake.Env.leanSrcPath`: Lake's source directory, then `LEAN_SRC_PATH`.
#[lean_obj::lean_export("Lake.Env.leanSrcPath", boxed)]
pub fn lean_src_path(env: &Obj) -> List<FilePath> {
    cons(field(field(env, 0), 1), init(env, 16))
}

fn shared_lib_path_of(env: &Obj) -> List<FilePath> {
    let mut v: Vec<FilePath> = lean_shared_lib_path(field(env, 1))
        .iter()
        .cloned()
        .collect();
    v.extend(init(env, 17).iter().cloned());
    List::from_vec(v)
}

/// `Lake.Env.sharedLibPath`: Lean's shared library path, then the initial one.
#[lean_obj::lean_export("Lake.Env.sharedLibPath")]
pub fn shared_lib_path(env: Obj) -> List<FilePath> {
    shared_lib_path_of(&env)
}

/// `Lake.Env.leanSearchPath`: Lake's and Lean's library directories, then the Lean path.
#[lean_obj::lean_export("Lake.Env.leanSearchPath", boxed)]
pub fn lean_search_path(env: &Obj) -> List<FilePath> {
    let rest = cons(field(field(env, 1), 3), lean_path_of(env));
    cons(field(field(env, 0), 3), rest)
}

/// `NameMap.toJson` of a `NameMap String`: its entries in order, keyed by their names.
fn name_map_json(m: &Obj) -> lean_types::lean::data::json::basic::Json {
    use lean_types::lean::data::json::basic::Json;
    use lean_types::lean_std::data::tree_map::raw::basic::Raw;
    fn walk(n: &Obj, out: &mut Vec<(LString, Obj)>) {
        if let Some(c) = n.ctor() {
            walk(c.field(3), out);
            let k = lean_types::init::prelude::Name::cast_ref(c.field(1)).clone();
            out.push((
                slean_init::core_data::init::data::to_string::name::name_to_string(k, true),
                c.field(2).clone(),
            ));
            walk(c.field(4), out);
        }
    }
    let mut entries = Vec::new();
    walk(m, &mut entries);
    let mut obj = Raw::<LString, Json>::from_obj(Obj::boxed(1));
    for (k, v) in entries {
        let v = Json::from_obj(Obj::new_ctor(3, [v], 0).finish());
        obj = crate::config::cache::insert_json(obj, k, v);
    }
    Json::from_obj(Obj::new_ctor(5, [obj.into_obj()], 0).finish())
}

type Vars = LArray<Prod<LString, LOption<LString>>>;

fn var(k: &str, v: LOption<LString>) -> Prod<LString, LOption<LString>> {
    Prod::new(LString::new(k), v)
}

fn opt_of(o: &Obj) -> LOption<LString> {
    LOption::<LString>::cast_ref(o).clone()
}

fn cache_dir(o: &Obj) -> std::option::Option<String> {
    LOption::<Obj>::cast_ref(o).get().map(fp_str)
}

/// `Lake.Env.noToolchainVars`: the variables that pin a toolchain, unset (the system cache kept).
#[lean_obj::lean_export("Lake.Env.noToolchainVars")]
pub fn no_toolchain_vars(env: Obj) -> Vars {
    let c = env.ctor().expect("an Env");
    let cache = if c.u8(1) != 0 {
        some_str(String::new())
    } else {
        LOption::from_option(cache_dir(c.field(9)).map(|d| LString::new(&d)))
    };
    let none = LOption::<LString>::none;
    LArray::from_vec(vec![
        var("ELAN_TOOLCHAIN", none()),
        var("LAKE", none()),
        var("LAKE_CACHE_DIR", cache),
        var("LAKE_OVERRIDE_LEAN", none()),
        var("LAKE_HOME", none()),
        var("LEAN", none()),
        var("LEAN_GITHASH", none()),
        var("LEAN_SYSROOT", none()),
        var("LEAN_AR", none()),
    ])
}

fn base_vars_of(env: &Obj) -> Vec<Prod<LString, LOption<LString>>> {
    let c = env.ctor().expect("an Env");
    let (lake, lean) = (c.field(0), c.field(1));
    let elan = LOption::<Obj>::cast_ref(c.field(2)).get().cloned();
    let toolchain = LString::cast_ref(c.field(19)).as_str().to_string();
    let config = match LOption::<FilePath>::cast_ref(c.field(10)).get() {
        Some(p) => p.to_string().as_str().to_string(),
        None => String::new(),
    };
    let urls = slean_lean::data::data::json::compress(name_map_json(c.field(5)));
    vec![
        var(
            "ELAN",
            LOption::from_option(elan.as_ref().map(|e| LString::new(&fp_str(field(e, 1))))),
        ),
        var(
            "ELAN_HOME",
            LOption::from_option(elan.as_ref().map(|e| LString::new(&fp_str(field(e, 0))))),
        ),
        var(
            "ELAN_TOOLCHAIN",
            if toolchain.is_empty() {
                LOption::none()
            } else {
                some_str(toolchain)
            },
        ),
        var("LAKE", some_str(fp_str(field(lake, 5)))),
        var("LAKE_HOME", some_str(fp_str(field(lake, 0)))),
        var("LAKE_CONFIG", some_str(config)),
        var("LAKE_PKG_URL_MAP", LOption::some(urls)),
        var(
            "LAKE_NO_CACHE",
            some_str(if c.u8(0) != 0 { "true" } else { "false" }.to_string()),
        ),
        var("LAKE_CACHE_KEY", opt_of(c.field(11))),
        var("LAKE_CACHE_ARTIFACT_ENDPOINT", opt_of(c.field(12))),
        var("LAKE_CACHE_REVISION_ENDPOINT", opt_of(c.field(13))),
        var("LAKE_CACHE_SERVICE", opt_of(c.field(14))),
        var("LEAN", some_str(fp_str(field(lean, 7)))),
        var("LEAN_SYSROOT", some_str(fp_str(field(lean, 0)))),
        var("LEAN_AR", some_str(fp_str(field(lean, 13)))),
        var("LEAN_CC", lean_cc_q(lean)),
    ]
}

/// `Lake.Env.baseVars`: the variables that describe the environment.
#[lean_obj::lean_export("Lake.Env.baseVars")]
pub fn base_vars(env: Obj) -> Vars {
    LArray::from_vec(base_vars_of(&env))
}

fn search_path_string(p: &List<FilePath>) -> String {
    p.iter()
        .map(|f| f.to_string().as_str().to_string())
        .collect::<Vec<_>>()
        .join(":")
}

/// `Lake.Env.vars`: the base variables, the cache settings and the search paths `lake env` sets.
#[lean_obj::lean_export("Lake.Env.vars")]
pub fn vars(env: Obj) -> Vars {
    let c = env.ctor().expect("an Env");
    let mut v = base_vars_of(&env);
    let flag = |o: &Obj| match LOption::<Boxed<bool>>::cast_ref(o).get() {
        Some(b) => if b.get() { "true" } else { "false" }.to_string(),
        None => String::new(),
    };
    v.push(var(
        "LAKE_CACHE_DIR",
        some_str(cache_dir(c.field(8)).unwrap_or_default()),
    ));
    v.push(var("LAKE_ARTIFACT_CACHE", some_str(flag(c.field(6)))));
    v.push(var("LAKE_RESTORE_ARTIFACTS", some_str(flag(c.field(7)))));
    v.push(var(
        "LEAN_PATH",
        some_str(search_path_string(&lean_path_of(&env))),
    ));
    v.push(var(
        "LEAN_SRC_PATH",
        some_str(search_path_string(&lean_src_path(&env))),
    ));
    v.push(var("LEAN_GITHASH", LOption::some(githash(&env))));
    v.push(var("PATH", some_str(search_path_string(&bin_path(&env)))));
    v.push(var(
        SHARED_LIB_PATH_ENV_VAR.get().as_str(),
        some_str(search_path_string(&shared_lib_path_of(&env))),
    ));
    LArray::from_vec(v)
}

/// `NameMap.fromJson?` of strings: a JSON object's string values under their keys as names
/// (`[anonymous]` the anonymous name), in key order.
fn name_map_of_strings(j: &lean_types::lean::data::json::basic::Json) -> Result<Obj, String> {
    use lean_types::init::prelude::{Name, NameApi, NameView};
    use slean_rt::containers::TreeMapExt;
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    type JsonMap = lean_types::lean_std::data::tree_map::basic::TreeMap<LString, Obj>;
    let Some(c) = j.as_obj().ctor().filter(|c| c.tag() == 5) else {
        let p = slean_lean::data::data::json::pretty(j.clone(), &lean_obj::Nat::from_u64(80));
        return Err(format!("expected a `NameMap`, got '{}'", p.as_str()));
    };
    let r = JsonMap::cast_ref(c.field(0)).foldl(Ok(NameMap::empty()), |m, k, v| {
        let m = m?;
        if k.as_str() == "[anonymous]" {
            let v = crate::util::json_object::json_str(v)?;
            return Ok(m.insert(
                slean_rt::containers::name::quick_cmp,
                Name::anonymous(),
                v.into_obj(),
            ));
        }
        let n = slean_init::core_data::init::meta::defs::string_to_name(k.clone());
        if matches!(n.view(), NameView::Anonymous) {
            return Err(format!("expected a `Name`, got '{}'", k.as_str()));
        }
        let v = crate::util::json_object::json_str(v)?;
        Ok(m.insert(slean_rt::containers::name::quick_cmp, n, v.into_obj()))
    });
    r.map(NameMap::into_obj)
}

/// `Env.compute.computePkgUrlMap` (private): the package URLs of `LAKE_PKG_URL_MAP` (a JSON
/// object), none when it is unset.
#[lean_obj::lean_export(
    "_private.Lake.Config.Env.0.Lake.Env.compute.computePkgUrlMap",
    io,
    boxed
)]
pub fn env_compute_compute_pkg_url_map() -> Result<Obj, LString> {
    use slean_rt::containers::TreeMapExt;
    type NameMap =
        lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>;
    let Some(s) = get_env("LAKE_PKG_URL_MAP") else {
        return Ok(NameMap::empty().into_obj());
    };
    crate::config::cache::json_parse(&s)
        .and_then(|j| name_map_of_strings(&j))
        .map_err(|e| LString::new(&format!("'LAKE_PKG_URL_MAP' has invalid JSON: {e}")))
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

/// `Lake.instInhabitedEnv.default` and `Lake.instInhabitedEnv`: the derived default over the
/// default Lake and Lean installations (every option `none`, every string empty, every search
/// path `[]`, the URL map empty and both flags false).
pub fn inst_inhabited_env() -> Obj {
    let none = || Obj::boxed(0);
    let empty = || LString::new("").into_obj();
    let fields = [
        crate::config::install_path::inst_inhabited_lake_install(),
        crate::config::install_path::inst_inhabited_lean_install(),
        none(),
        empty(),
        empty(),
        // An empty `NameMap` is the tree's `leaf` (constructor 1).
        Obj::boxed(1),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        // `List.nil`
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        empty(),
    ];
    // `noCache`, `noSystemCache`
    Obj::new_ctor(0, fields, 2).u8(0, 0).u8(1, 0).finish()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::global! {
        pub static G_L_LAKE_INSTINHABITEDLAKEINSTALL_DEFAULT: lean_obj::Obj = "l_Lake_instInhabitedLakeInstall_default";
        pub static G_L_LAKE_INSTINHABITEDLEANINSTALL_DEFAULT: lean_obj::Obj = "l_Lake_instInhabitedLeanInstall_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedEnv", module = "Lake.Config.Env")] pub c_l_lake_instinhabitedenv "Lake.instInhabitedEnv" = { c_l_lake_instinhabitedenv_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedEnv.default", module = "Lake.Config.Env")] pub c_l_lake_instinhabitedenv_default "Lake.instInhabitedEnv.default" = {
        let v210_x_1 = boxed(0);
        let v210_x_2 = 0u8;
        let v210_x_3 = boxed(1);
        let v210_x_4 = s("");
        let v210_x_5 = boxed(0);
        let v210_x_6 = G_L_LAKE_INSTINHABITEDLEANINSTALL_DEFAULT.get().clone();
        let v210_x_7 = G_L_LAKE_INSTINHABITEDLAKEINSTALL_DEFAULT.get().clone();
        ctor(0, [v210_x_7.clone(), v210_x_6.clone(), v210_x_5.clone(), v210_x_4.clone(), v210_x_4.clone(), v210_x_3.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_5.clone(), v210_x_1.clone(), v210_x_1.clone(), v210_x_1.clone(), v210_x_1.clone(), v210_x_4.clone()], 4).u8(0, v210_x_2).u8(1, v210_x_2).u8(2, v210_x_2).u8(3, v210_x_2).finish()
    } }
}
