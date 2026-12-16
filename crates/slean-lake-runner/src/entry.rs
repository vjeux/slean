//! slean-build's loader of `lakefile.lean` workspaces, in the `lake` process (spec 031 FR14, FR25,
//! FR26, FR35; the coordinator's Step 2B): `lake build …` and `lake setup-file …` whose workspace
//! needs Lake's loader. The workspace is loaded with Lake's exported loader (`Lake.loadWorkspace`:
//! slean-lake's Rust ports, the user's `lakefile.lean` elaborated by slean's frontend as user code
//! importing Lake) and described ([`crate::describe`]) for slean-build's native build, which asks
//! its probes here too ([`crate::probe`]). slean's `lake` runs the native path again inside Lean's
//! `main` ([`main_in_lean`]) when it finds the loader needed, with this loader registered
//! (`slean_build::lake::offer::set_in_process`).
//!
//! The workspace is loaded once, as Lake's `build` loads it: its log printed as it comes (on
//! standard error, at the options' level and ANSI mode), and whether it logged anything recorded
//! (FR26). A failed load exits with 1, its errors printed. When slean does not build it, the rest
//! of Lake's command runs here on the loaded workspace (Lake/CLI/Main.lean's `build` after
//! `loadWorkspace`: `parseTargetSpecs`, the empty-targets warning, the buildable check,
//! `Workspace.runBuild (buildSpecs specs)`; Serve.lean's `setupFile`: `Workspace.runBuild
//! (setupServerModule …)` and the `ModuleSetup` printed), so a load's side effects (a manifest
//! written, dependencies cloned) and its messages happen once.
//!
//! The loader declines (`None`) a command line it does not run exactly as Lake would: another
//! command, an option it does not know. Lake's own CLI then runs it.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error as IoError;

lean_obj::import! {
    /// `Lake.cli args` (`BaseIO ExitCode`): Lake's own command line.
    fn lake_cli(args: Obj) -> u32 = "l_Lake_cli";
    /// `Lake.findInstall?` (`BaseIO`): the Elan, Lean and Lake installations.
    fn find_install_q() -> Obj = "l_Lake_findInstall_x3f";
    /// `Lake.Env.compute lake lean elan? noCache` (`EIO String`).
    fn env_compute(lake: Obj, lean: Obj, elan: Obj, no_cache: &Obj) -> Result<Obj, LString> = "l_Lake_Env_compute";
    /// `Lake.loadWorkspace cfg` (`LoggerIO`).
    fn load_workspace(cfg: Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_loadWorkspace";
    /// `Lake.Manifest.loadEntries file`: the packages a `--packages` file names.
    fn manifest_load_entries(file: FilePath) -> Result<LArray<Obj>, IoError> = "l_Lake_Manifest_loadEntries";
    /// `Lake.OutStream.logEntry out e minLv ansiMode` (`BaseIO Unit`).
    fn out_stream_log_entry(out: &Obj, e: &Obj, min_lv: u8, ansi: u8) -> Obj = "l_Lake_OutStream_logEntry";
    /// `Lake.parseTargetSpecs ws specs` (`EIO CliError`).
    fn parse_target_specs(ws: &Obj, specs: &Obj) -> Result<LArray<Obj>, Obj> = "l_Lake_parseTargetSpecs";
    /// `Lake.CliError.toString e`.
    fn cli_error_to_string(e: Obj) -> LString = "l_Lake_CliError_toString";
    /// `Lake.BuildInfo.key info`.
    fn build_info_key(info: Obj) -> Obj = "l_Lake_BuildInfo_key";
    /// `Lake.BuildKey.toSimpleString key`.
    fn build_key_to_simple_string(key: Obj) -> LString = "l_Lake_BuildKey_toSimpleString";
    /// `Lake.buildSpecs specs` (`FetchM`: its six arguments).
    fn build_specs(specs: Obj, a0: Obj, a1: &Obj, a2: &Obj, a3: &Obj, a4: &Obj, a5: Obj) -> Obj = "l_Lake_buildSpecs";
    /// `Lake.Workspace.runBuild ws build cfg` (`IO`).
    fn workspace_run_build(alpha: Obj, ws: Obj, build: Obj, cfg: Obj) -> Result<Obj, IoError> = "l_Lake_Workspace_runBuild";
    /// `Lake.parsePackageSpec ws spec` (`Except CliError Package`).
    fn parse_package_spec(ws: &Obj, spec: LString) -> Obj = "l_Lake_parsePackageSpec";
    /// `Lake.Workspace.root ws`.
    fn workspace_root(ws: Obj) -> Obj = "l_Lake_Workspace_root";
    /// `Lake.setupServerModule fileName path header?` (`FetchM`: its six arguments).
    fn setup_server_module(file_name: LString, path: FilePath, header: Obj, a0: Obj, a1: &Obj, a2: &Obj, a3: &Obj, a4: &Obj, a5: Obj) -> Obj = "l_Lake_setupServerModule";
    /// `Lake.realConfigFile cfgFile` (`BaseIO`).
    fn real_config_file(cfg_file: FilePath) -> FilePath = "l_Lake_realConfigFile";
    /// `Lake.resolvePath path` (`BaseIO`).
    fn resolve_path(path: FilePath) -> FilePath = "l_Lake_resolvePath";
    /// `ToJson ModuleSetup`.
    fn module_setup_to_json(s: Obj) -> lean_types::lean::data::json::basic::Json = "l_Lean_instToJsonModuleSetup_toJson";
    /// `FromJson ModuleHeader` (`Except String ModuleHeader`).
    fn module_header_from_json(j: lean_types::lean::data::json::basic::Json) -> Obj = "l_Lean_instFromJsonModuleHeader_fromJson";
}

/// What the loader needs from a command line: the options that shape the load and the build, the
/// targets, and the command line itself.
#[derive(Debug, Default, PartialEq)]
pub struct Invocation {
    pub root_dir: String,
    pub config_file: String,
    pub packages: Option<String>,
    pub reconfigure: bool,
    pub keep_toolchain: bool,
    /// `--no-cache` (`Some(true)`), `--try-cache` (`Some(false)`).
    pub no_cache: Option<bool>,
    /// `-K key[=value]`: the configuration options (`lakeOpts`), in order.
    pub config_opts: Vec<(String, String)>,
    /// `Verbosity` (0 quiet, 1 normal, 2 verbose), `--log-level` (`outLv?`), the fail level
    /// (`LogLevel`: 0 trace, 1 info, 2 warning, 3 error) and `AnsiMode` (0 auto, 1 ansi,
    /// 2 noAnsi).
    pub verbosity: u8,
    pub out_lv: Option<u8>,
    pub fail_lv: u8,
    pub ansi: u8,
    pub no_build: bool,
    pub fail_fast: bool,
    pub trust_hash: bool,
    pub allow_empty: bool,
    /// `--update` (`-U`, deprecated: [`Self::deprecated_u`]) and `--old`.
    pub update_deps: bool,
    pub deprecated_u: bool,
    pub old_mode: bool,
    /// `-o` (`outputsFile?`) and `--package` (`package?`).
    pub outputs_file: Option<String>,
    pub package: Option<String>,
    /// `build`, `setup-file`, `shake`, `query` or `self-check`.
    pub command: String,
    /// spec 031 FR40: `Shake.Args`' bytes as the options set them (`keepImplied`, `keepPrefix`,
    /// `keepPublic`, `addPublic`, `force`, `githubStyle`, `explain`, `trace`, `fix`), `--only`'s
    /// modules, and `--add-downstream`/`--add-public-downstream`'s (the module, whether public;
    /// `shake_twice` when given twice, Lake's error).
    pub shake_flags: [bool; 9],
    pub only_mods: Vec<String>,
    pub add_downstream: Option<(String, bool)>,
    pub shake_twice: bool,
    /// `--json`/`-J` (`OutFormat.json`), `--text` (`.text`, the default): `lake query`'s output.
    pub json: bool,
    /// The command's arguments: `build`'s target specifications, `setup-file`'s file and header.
    pub targets: Vec<String>,
    pub rest: Vec<String>,
}

impl Invocation {
    /// `LakeOptions.outLv`: `--log-level`, else `Verbosity.minLogLv`.
    pub fn out_lv(&self) -> u8 {
        self.out_lv.unwrap_or(match self.verbosity {
            0 => 2,
            1 => 1,
            _ => 0,
        })
    }
}

/// Options without an argument that change neither the load nor the build (Lake/CLI/Main.lean,
/// `lakeLongOption`), and slean's own.
const PLAIN_LONG: [&str; 5] = [
    "--offline",
    "--no-overwrite",
    "--force-overwrite",
    "--no-cdn",
    "--olean",
];

/// `LogLevel.ofString?`.
fn log_level(s: &str) -> Option<u8> {
    match s.to_lowercase().as_str() {
        "trace" => Some(0),
        "info" | "information" => Some(1),
        "warn" | "warning" => Some(2),
        "error" => Some(3),
        _ => None,
    }
}

/// The command line with each option's attached argument split off, as Lake's CLI splits it
/// (Lake/Util/Cli.lean): `--long=arg` and `"--long arg"`, `-x=arg` and `"-x arg"`; nothing after
/// `--` is touched.
fn split_options(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--" {
            out.push(a.clone());
            out.extend(it.by_ref().cloned());
            break;
        }
        let split = if a.starts_with("--") {
            a.find('=').or_else(|| a.find(' '))
        } else if a.starts_with('-') && matches!(a.as_bytes().get(2), Some(b'=' | b' ')) {
            Some(2)
        } else {
            None
        };
        match split {
            Some(i) => {
                out.push(a[..i].to_string());
                out.push(a[i + 1..].to_string());
            }
            None => out.push(a.clone()),
        }
    }
    out
}

/// Parses `lake build …` or `lake setup-file …` (`None` when the loader declines it): every
/// option one whose effect the loader reproduces.
pub fn parse(args: &[String]) -> Option<Invocation> {
    let mut inv = Invocation {
        root_dir: ".".into(),
        config_file: "lakefile".into(),
        verbosity: 1,
        fail_lv: 3,
        trust_hash: true,
        ..Invocation::default()
    };
    let mut command = None;
    let args = split_options(args);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        inv.rest.push(a.clone());
        if a == "--" {
            let tail: Vec<String> = it.by_ref().cloned().collect();
            inv.rest.extend(tail.iter().cloned());
            if command.is_none() {
                return None;
            }
            inv.targets.extend(tail);
            break;
        }
        let mut arg = |rest: &mut Vec<String>| -> Option<String> {
            let v = it.next()?.clone();
            rest.push(v.clone());
            Some(v)
        };
        match a.as_str() {
            "-d" | "--dir" => inv.root_dir = arg(&mut inv.rest)?,
            "-f" | "--file" => inv.config_file = arg(&mut inv.rest)?,
            "--packages" => inv.packages = Some(arg(&mut inv.rest)?),
            "--log-level" => inv.out_lv = Some(log_level(&arg(&mut inv.rest)?)?),
            "--fail-level" => inv.fail_lv = log_level(&arg(&mut inv.rest)?)?,
            "-R" | "--reconfigure" => inv.reconfigure = true,
            "-K" => {
                let kv = arg(&mut inv.rest)?;
                inv.config_opts.push(key_value(&kv));
            }
            o if o.starts_with("-K") => inv.config_opts.push(key_value(&o[2..])),
            "--keep-toolchain" => inv.keep_toolchain = true,
            "--no-cache" => inv.no_cache = Some(true),
            "--try-cache" => inv.no_cache = Some(false),
            "-q" | "--quiet" => inv.verbosity = 0,
            "-v" | "--verbose" => inv.verbosity = 2,
            "--ansi" => inv.ansi = 1,
            "--no-ansi" => inv.ansi = 2,
            "--wfail" => inv.fail_lv = 2,
            "--iofail" => inv.fail_lv = 1,
            "--no-build" => inv.no_build = true,
            "--fail-fast" => inv.fail_fast = true,
            "-H" | "--rehash" => inv.trust_hash = false,
            "--allow-empty" => inv.allow_empty = true,
            "--update" => inv.update_deps = true,
            "-U" => {
                inv.update_deps = true;
                inv.deprecated_u = true;
            }
            "--old" => inv.old_mode = true,
            "-o" => inv.outputs_file = Some(arg(&mut inv.rest)?),
            "--package" => inv.package = Some(arg(&mut inv.rest)?),
            // spec 031 FR40: `lake shake`'s options (`lakeLongOption`).
            "--keep-implied" => inv.shake_flags[0] = true,
            "--keep-prefix" => inv.shake_flags[1] = true,
            "--keep-public" => inv.shake_flags[2] = true,
            "--add-public" => inv.shake_flags[3] = true,
            "--force" => inv.shake_flags[4] = true,
            "--gh-style" => inv.shake_flags[5] = true,
            "--explain" => inv.shake_flags[6] = true,
            "--trace" => inv.shake_flags[7] = true,
            "--fix" => inv.shake_flags[8] = true,
            "--only" => inv.only_mods.push(arg(&mut inv.rest)?),
            o @ ("--add-downstream" | "--add-public-downstream") => {
                let m = arg(&mut inv.rest)?;
                if inv.add_downstream.is_some() {
                    inv.shake_twice = true;
                } else {
                    inv.add_downstream = Some((m, o == "--add-public-downstream"));
                }
            }
            "--json" | "-J" => inv.json = true,
            "--text" => inv.json = false,
            o if PLAIN_LONG.contains(&o) => {}
            o if o.starts_with('-') && o.len() > 1 => return None,
            _ if command.is_none() => command = Some(a.clone()),
            _ => inv.targets.push(a.clone()),
        }
    }
    inv.command = command?;
    matches!(
        inv.command.as_str(),
        "build" | "setup-file" | "shake" | "query" | "self-check"
    )
    .then_some(inv)
}

/// `Lake.setConfigOpt kvPair`'s split: `key[=value]` (the value empty without one).
fn key_value(kv: &str) -> (String, String) {
    match kv.split_once('=') {
        None => (kv.to_string(), String::new()),
        Some((k, v)) => (k.to_string(), v.to_string()),
    }
}

/// `none`, and `some v`.
fn none() -> Obj {
    Obj::boxed(0)
}

fn some(v: Obj) -> Obj {
    Obj::new_ctor(1, [v], 0).finish()
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `a / b` (`System.FilePath.join`: the separator between them, whatever `b` is).
fn join(a: &str, b: &str) -> String {
    format!("{a}/{b}")
}

/// `Lean.Options.empty` (Lean's own global).
fn empty_options() -> Obj {
    slean_data::lean_globals::lean::data::options::EMPTY
        .get()
        .clone()
        .into_obj()
}

/// The configuration options as Lake's `setConfigOpt` makes them: each key `String.toName`'d into
/// a `NameMap String` (a `Std.TreeMap` under `Name.quickCmp`), a later one replacing an earlier.
fn config_opts(kvs: &[(String, String)]) -> Obj {
    use lean_containers::TreeMapExt;
    type NameMap =
        lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>;
    let mut m = NameMap::empty();
    for (k, v) in kvs {
        let key = lean_calls::init::meta::defs::string_to_name(LString::new(k));
        m = m.insert(
            lean_containers::name::quick_cmp,
            key,
            LString::new(v).into_obj(),
        );
    }
    m.into_obj()
}

/// The `LoadConfig` of `inv` (Lake/Load/Config.lean, v4.36: the objects `lakeEnv`, `lakeArgs?`,
/// `wsDir`, `pkgIdx`, `pkgName`, `relPkgDir`, `pkgDir`, `relConfigFile`, `configFile`,
/// `configLang?`, `relManifestFile`, `packageOverrides`, `lakeOpts`, `leanOpts`, `scope`,
/// `remoteUrl`, then the bytes `reconfigure`, `updateDeps`, `updateToolchain`), as
/// `LakeOptions.mkLoadConfig` makes it. `None` when the root directory does not resolve or the
/// environment cannot be computed (Lake's own CLI then says why).
fn load_config(inv: &Invocation, args: &[String]) -> Option<Obj> {
    let ws_dir = std::fs::canonicalize(&inv.root_dir).ok()?;
    let ws_dir = ws_dir.to_str()?.to_string();
    let installs = find_install_q();
    let field = |o: &Obj, i: usize| o.ctor().expect("a pair").field(i).clone();
    let (elan, rest) = (field(&installs, 0), field(&installs, 1));
    let (lean, lake) = (field(&rest, 0), field(&rest, 1));
    let unwrap = |o: Obj| o.ctor().map(|c| c.field(0).clone());
    let no_cache = match inv.no_cache {
        None => none(),
        Some(b) => some(Obj::boxed(usize::from(b))),
    };
    let env = env_compute(unwrap(lake)?, unwrap(lean)?, elan, &no_cache).ok()?;
    let overrides = match &inv.packages {
        None => LArray::<Obj>::new(),
        Some(file) => manifest_load_entries(path(file)).ok()?,
    };
    let lake_args = LArray::from_vec(args.iter().map(|a| LString::new(a)).collect::<Vec<_>>());
    let fields = [
        env,
        some(lake_args.into_obj()),
        path(&ws_dir).into_obj(),
        Nat::from_u64(0).into_obj(),
        // `Name.anonymous`.
        Obj::boxed(0),
        path(".").into_obj(),
        path(&ws_dir).into_obj(),
        path(&inv.config_file).into_obj(),
        path(&join(&ws_dir, &inv.config_file)).into_obj(),
        none(),
        path("lake-manifest.json").into_obj(),
        overrides.into_obj(),
        config_opts(&inv.config_opts),
        empty_options(),
        LString::new("").into_obj(),
        LString::new("").into_obj(),
    ];
    Some(
        Obj::new_ctor(0, fields, 3)
            .u8(0, u8::from(inv.reconfigure))
            .u8(1, u8::from(inv.update_deps))
            .u8(2, u8::from(!inv.keep_toolchain))
            .finish(),
    )
}

/// Whether the load logged an entry, at any level (spec 031 FR26: only a quiet load's description
/// is recorded).
static LOGGED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The load's logger (`LogConfig.getLogger` of the options' `toLogConfig`: standard error, the
/// options' level and ANSI mode), recording in [`LOGGED`] that it was given an entry.
fn recording_logger(min_lv: u8, ansi: u8) -> Obj {
    Closure::from_fn(2, move |a| {
        LOGGED.store(true, std::sync::atomic::Ordering::Relaxed);
        out_stream_log_entry(&Obj::boxed(1), &a[0], min_lv, ansi);
        Obj::boxed(0)
    })
    .into_obj()
}

/// A `LogEntry` of `level` (`LogLevel`'s byte).
fn entry(level: u8, msg: &str) -> Obj {
    Obj::new_ctor(0, [LString::new(msg).into_obj()], 1)
        .u8(0, level)
        .finish()
}

/// `MainM`'s `logError msg` then `exit 1` (its logger: standard error, `info`, ANSI auto): how
/// Lake's CLI ends on a `CliError` or an `IO` error.
fn main_error(msg: &str) -> u32 {
    out_stream_log_entry(&Obj::boxed(1), &entry(3, msg), 1, 0);
    1
}

/// `LakeOptions.mkBuildConfig opts (out := .stdout) (showSuccess := true)` (Lake/Build/Context.lean,
/// v4.36): its `LogConfig` (`out`, then the bytes `failLv`, `outLv`, `ansiMode`), then
/// `outputsFile?` none, `outputsIdx` 0, `leanOptOverrides` empty, `macosxDeploymentTarget?` none,
/// and the bytes `oldMode`, `trustHash`, `noBuild`, `failFast`, `verbosity`, `showSuccess`.
fn build_config(inv: &Invocation, outputs_pkg: Option<&Obj>) -> Obj {
    use lean_containers::TreeMapExt;
    type NameMap =
        lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>;
    let log_cfg = Obj::new_ctor(0, [Obj::boxed(0)], 3)
        .u8(0, inv.fail_lv)
        .u8(1, inv.out_lv())
        .u8(2, inv.ansi)
        .finish();
    Obj::new_ctor(
        0,
        [
            log_cfg,
            // `outputsFile?`, kept with an outputs package; `outputsIdx`, its `wsIdx` (field 0).
            match (&inv.outputs_file, outputs_pkg) {
                (Some(f), Some(_)) => some(path(f).into_obj()),
                _ => none(),
            },
            outputs_pkg.map_or_else(
                || Nat::from_u64(0).into_obj(),
                |p| p.ctor().expect("a Package").field(0).clone(),
            ),
            NameMap::empty().into_obj(),
            none(),
        ],
        6,
    )
    .u8(0, u8::from(inv.old_mode))
    .u8(1, u8::from(inv.trust_hash))
    .u8(2, u8::from(inv.no_build))
    .u8(3, u8::from(inv.fail_fast))
    .u8(4, inv.verbosity)
    .u8(5, 1)
    .finish()
}

/// `CliError.invalidBuildTarget key` (its constructor index, 18).
fn invalid_build_target(key: LString) -> Obj {
    Obj::new_ctor(18, [key.into_obj()], 0).finish()
}

/// A `List String` of `items`.
fn string_list(items: &[String]) -> Obj {
    items.iter().rev().fold(Obj::boxed(0), |tail, a| {
        Obj::new_ctor(1, [LString::new(a).into_obj(), tail], 0).finish()
    })
}

/// The rest of Lake's `build` (Lake/CLI/Main.lean) on the loaded workspace `ws`: its exit code.
fn build_loaded(inv: &Invocation, ws: Obj) -> u32 {
    let specs = match parse_target_specs(&ws, &string_list(&inv.targets)) {
        Ok(s) => s,
        Err(e) => return main_error(cli_error_to_string(e).as_str()),
    };
    if specs.is_empty() && !inv.allow_empty {
        let warning = "no targets specified and no default targets configured\
            \n  Note: This will be an error in a future version of Lake.\
            \n  Hint: This warning (or error) can be suppressed with '--allow-empty'.";
        out_stream_log_entry(&Obj::boxed(1), &entry(2, warning), 1, 0);
        if inv.fail_lv <= 2 {
            return 1;
        }
    }
    for spec in specs.iter() {
        let c = spec.ctor().expect("a BuildSpec");
        // `buildable`: the structure's byte; `info` its first field.
        if c.u8(0) == 0 {
            let key = build_key_to_simple_string(build_info_key(c.field(0).clone()));
            return main_error(cli_error_to_string(invalid_build_target(key)).as_str());
        }
    }
    // `outputsPackage?`: `--package`'s, the root with `-o` alone.
    let outputs_pkg = match (&inv.outputs_file, &inv.package) {
        (Some(_), Some(spec)) => {
            let r = parse_package_spec(&ws, LString::new(spec));
            let c = r.ctor().expect("an Except");
            // `Except`: `error` is constructor 0, `ok` 1.
            if c.tag() == 0 {
                return main_error(cli_error_to_string(c.field(0).clone()).as_str());
            }
            Some(c.field(0).clone())
        }
        (Some(_), None) => Some(workspace_root(ws.clone())),
        (None, Some(_)) => return main_error("`--package` requires `-o`"),
        (None, None) => None,
    };
    let cfg = build_config(inv, outputs_pkg.as_ref());
    let specs = lean_obj::Shared::new(specs.into_obj());
    let build = Closure::from_fn(7, move |a| {
        build_specs(
            specs.get().clone(),
            a[0].clone(),
            &a[1],
            &a[2],
            &a[3],
            &a[4],
            a[5].clone(),
        )
    })
    .into_obj();
    match workspace_run_build(Obj::boxed(0), ws.clone(), build, cfg) {
        Ok(_) => {
            refresh_region_archives(&ws);
            0
        }
        Err(e) => main_error(slean_init::system::init::system::io_error::to_string(e).as_str()),
    }
}

/// spec 038 FR7: after a build, each workspace package's library directory gets its region
/// archive brought up to date when that is cheap (`Policy::WhenCheap`), as `slean build` and the
/// native path do. Lake never reads the archive, so no trace changes; a failure is reported and the
/// build still succeeds.
fn refresh_region_archives(ws: &Obj) {
    lean_obj::import! {
        /// `Lake.Package.leanLibDir pkg`.
        fn package_lean_lib_dir(pkg: Obj) -> LString = "l_Lake_Package_leanLibDir";
    }
    // `Workspace.packages` (field 4, v4.35 and v4.36).
    let Some(packages) = ws.ctor().map(|c| c.field(4).clone()) else {
        return;
    };
    for pkg in LArray::<Obj>::cast_ref(&packages).iter() {
        let dir = std::path::PathBuf::from(package_lean_lib_dir(pkg.clone()).as_str());
        if !dir.is_dir() {
            continue;
        }
        let policy = slean_olean_abi::archive::Policy::WhenCheap;
        if let Err(e) = slean_olean_abi::archive::refresh(&dir, policy) {
            eprintln!("warning: region archive of {}: {e}", dir.display());
        }
    }
}

/// The native path again inside Lean's `main` (`slean_lake::lake_main::run_with`; `args`: Lake's
/// command line, a `List String`), with this loader registered: what it runs natively, else Lake's
/// own CLI on the command line (the native path's replacement arguments when it consumed input
/// they now carry). Its exit code (a boxed `UInt32`).
pub fn main_in_lean(args: Obj) -> Result<Obj, Obj> {
    let mut list = Vec::new();
    let mut l = &args;
    while let Some(c) = l.ctor() {
        list.push(LString::cast_ref(c.field(0)).as_str().to_string());
        l = c.field(1);
    }
    slean_build::lake::offer::set_in_process(&LOADER);
    use slean_build::lake::native::Lake;
    let code = match slean_build::lake::native::try_lake(&list) {
        Lake::Ran(code) => code as u32,
        Lake::Delegate(relayed) => lake_cli(string_list(relayed.as_deref().unwrap_or(&list))),
        // Not with the loader registered; Lake's own CLI regardless.
        Lake::InLean => lake_cli(string_list(&list)),
    };
    Ok(Obj::boxed(code as usize))
}

/// The loader slean-build calls (spec 031 FR35).
struct Loader;

static LOADER: Loader = Loader;

/// A loaded workspace awaiting slean-build's decision: `build`'s, or `setup-file`'s with its file
/// and header.
struct Loaded {
    inv: Invocation,
    ws: Obj,
    setup: Option<Setup>,
}

/// `setup-file`'s file, as given and resolved, and its header.
struct Setup {
    file: String,
    path: FilePath,
    header: Option<Obj>,
}

impl slean_build::lake::offer::InProcess for Loader {
    fn describe(
        &self,
        args: &[String],
    ) -> Result<(String, Box<dyn slean_build::lake::offer::Session>), i32> {
        match load(args) {
            Ok((text, loaded)) => Ok((text, Box::new(loaded))),
            Err(code) => Err(code as i32),
        }
    }

    fn load_package(
        &self,
        load: &slean_build::lake::offer::PackageLoad,
    ) -> Result<(String, bool), ()> {
        let cfg = dep_load_config(load).ok_or(())?;
        let r = load_package_sym(cfg, LArray::<Obj>::new().into_obj());
        let c = r.ctor().ok_or(())?;
        // `LogIO`'s result: 0 `ok a log`, 1 `error pos log`; a `Log` is its array of entries.
        replay_log(c.field(1), load.out_lv, load.ansi);
        if c.tag() != 0 {
            return Err(());
        }
        let pkg = c.field(0);
        // `Package.postUpdateHooks` (field 20).
        let hooks = !LArray::<Obj>::cast_ref(pkg.ctor().ok_or(())?.field(20)).is_empty();
        Ok((crate::describe::package_toml(pkg), hooks))
    }

    fn post_update_hooks(&self, args: &[String]) -> i32 {
        post_update_hooks(args) as i32
    }

    fn shake(&self, args: &[String]) -> Option<i32> {
        shake_cmd(args).map(|c| c as i32)
    }

    fn query(&self, args: &[String]) -> Option<i32> {
        query_cmd(args).map(|c| c as i32)
    }

    fn self_check(&self, args: &[String]) -> Option<i32> {
        self_check_cmd(args).map(|c| c as i32)
    }

    fn config_string(
        &self,
        root: &slean_build::lake::offer::RootLoad,
        lang: u8,
    ) -> Result<(std::path::PathBuf, String), ()> {
        let cfg = root_load_config(root).ok_or(())?;
        let r = load_package_sym(cfg, LArray::<Obj>::new().into_obj());
        let c = r.ctor().ok_or(())?;
        replay_log(c.field(1), root.out_lv, root.ansi);
        if c.tag() != 0 {
            return Err(());
        }
        let pkg = c.field(0).clone();
        // `Package.configFile` (field 7).
        let config_file =
            std::path::PathBuf::from(LString::cast_ref(pkg.ctor().ok_or(())?.field(7)).as_str());
        let r = package_mk_config_string(pkg, lang, LArray::<Obj>::new().into_obj());
        let c = r.ctor().ok_or(())?;
        replay_log(c.field(1), root.out_lv, root.ansi);
        if c.tag() != 0 {
            return Err(());
        }
        Ok((
            config_file,
            LString::cast_ref(c.field(0)).as_str().to_string(),
        ))
    }
}

/// spec 031 FR39: the root's `LoadConfig` as `LakeOptions.mkLoadConfig` makes it for
/// `translate-config` (the configuration file `-f`'s or `lakefile`, its language detected by
/// `resolveConfigFile`; `-K`'s options).
fn root_load_config(root: &slean_build::lake::offer::RootLoad) -> Option<Obj> {
    let installs = find_install_q();
    let field = |o: &Obj, i: usize| o.ctor().expect("a pair").field(i).clone();
    let (elan, rest) = (field(&installs, 0), field(&installs, 1));
    let (lean, lake) = (field(&rest, 0), field(&rest, 1));
    let unwrap = |o: Obj| o.ctor().map(|c| c.field(0).clone());
    let env = env_compute(unwrap(lake)?, unwrap(lean)?, elan, &none()).ok()?;
    let dir = root.dir.display().to_string();
    let fields = [
        env,
        none(),
        path(&dir).into_obj(),
        Nat::from_u64(0).into_obj(),
        // `Name.anonymous`.
        Obj::boxed(0),
        path(".").into_obj(),
        path(&dir).into_obj(),
        path(&root.config_file).into_obj(),
        path(&join(&dir, &root.config_file)).into_obj(),
        none(),
        path("lake-manifest.json").into_obj(),
        LArray::<Obj>::new().into_obj(),
        config_opts(&root.opts),
        empty_options(),
        LString::new("").into_obj(),
        LString::new("").into_obj(),
    ];
    Some(
        Obj::new_ctor(0, fields, 3)
            .u8(0, 0)
            .u8(1, 0)
            .u8(2, 1)
            .finish(),
    )
}

lean_obj::import! {
    /// `Lake.loadPackage cfg` (`LogIO`: the log in, an `EResult` out).
    fn load_package_sym(cfg: Obj, log: Obj) -> Obj = "l_Lake_loadPackage";
    /// `Lake.Package.prettyName pkg`.
    fn package_pretty_name(pkg: Obj) -> LString = "l_Lake_Package_prettyName";
    /// `Lake.Package.mkConfigString pkg lang` (`LogIO`; `ConfigLang`: 0 `lean`, 1 `toml`).
    fn package_mk_config_string(pkg: Obj, lang: u8, log: Obj) -> Obj = "l_Lake_Package_mkConfigString";
}

/// A `LogIO` log replayed on standard error at `out_lv`, in the ANSI mode `ansi` (each entry at
/// or above the level).
fn replay_log(log: &Obj, out_lv: u8, ansi: u8) {
    for e in LArray::<Obj>::cast_ref(log).iter() {
        out_stream_log_entry(&Obj::boxed(1), e, out_lv, ansi);
    }
}

/// spec 031 FR34: the `LoadConfig` of a package's `lakefile.lean` (Lake/Load/Resolve.lean's
/// `mkDepLoadConfig` for a dependency, `loadWorkspaceRoot`'s for the root: its name anonymous,
/// index 0, directory `.`), its language known, its `lakeOpts` the requirement's options (the
/// root's `-K`).
fn dep_load_config(load: &slean_build::lake::offer::PackageLoad) -> Option<Obj> {
    let installs = find_install_q();
    let field = |o: &Obj, i: usize| o.ctor().expect("a pair").field(i).clone();
    let (elan, rest) = (field(&installs, 0), field(&installs, 1));
    let (lean, lake) = (field(&rest, 0), field(&rest, 1));
    let unwrap = |o: Obj| o.ctor().map(|c| c.field(0).clone());
    let env = env_compute(unwrap(lake)?, unwrap(lean)?, elan, &none()).ok()?;
    let s = |p: &std::path::Path| p.display().to_string();
    let fields = [
        env,
        none(),
        path(&s(&load.ws_dir)).into_obj(),
        Nat::from_u64(load.pkg_idx as u64).into_obj(),
        lean_calls::init::meta::defs::string_to_name(LString::new(&load.name)).into_obj(),
        path(&load.rel_pkg_dir).into_obj(),
        path(&s(&load.pkg_dir)).into_obj(),
        path(&load.rel_config_file).into_obj(),
        path(&s(&load.pkg_dir.join(&load.rel_config_file))).into_obj(),
        // `configLang? := some .lean`.
        some(Obj::boxed(0)),
        path(&load.rel_manifest_file).into_obj(),
        LArray::<Obj>::new().into_obj(),
        config_opts(&load.opts),
        empty_options(),
        LString::new(&load.scope).into_obj(),
        LString::new(&load.remote_url).into_obj(),
    ];
    Some(
        Obj::new_ctor(0, fields, 3)
            .u8(0, u8::from(load.reconfigure))
            .u8(1, 0)
            .u8(2, 1)
            .finish(),
    )
}

lean_obj::import! {
    /// `Lake.Workspace.defaultTargetRoots ws`.
    fn ws_default_target_roots(ws: &Obj) -> LArray<Obj> = "l_Lake_Workspace_defaultTargetRoots";
    /// `Lake.Workspace.checkNoBuild ws build` (`BaseIO Bool`).
    fn ws_check_no_build(erased: Obj, ws: Obj, build: Obj) -> bool = "l_Lake_Workspace_checkNoBuild";
    /// `Lake.buildSpecs specs`, partially applied (`FetchM`).
    pap fn build_specs_pap(specs: Obj) -> Closure = "l_Lake_buildSpecs___boxed" / 8;
    /// `Lake.Workspace.augmentedLeanPath ws`.
    fn ws_augmented_lean_path(ws: &Obj) -> Obj = "l_Lake_Workspace_augmentedLeanPath";
    /// `Lake.Workspace.augmentedLeanSrcPath ws`.
    fn ws_augmented_lean_src_path(ws: &Obj) -> Obj = "l_Lake_Workspace_augmentedLeanSrcPath";
    /// `Lake.Shake.run args srcSearchPath` (`IO UInt32`).
    fn shake_run(args: Obj, src: Obj) -> Result<u32, IoError> = "l_Lake_Shake_run";
    /// `IO.setRef` (`ST.Prim.Ref.set`, the runtime's `put`).
    fn st_ref_put(r: &Obj, v: Obj) -> Obj = "lean_st_ref_put";
}

lean_obj::global! {
    /// `Lean.searchPathRef`.
    pub static SEARCH_PATH_REF: Obj = "l_Lean_searchPathRef";
}

/// spec 031 FR40: `lake shake [<module>...]` (Lake/CLI/Main.lean's `lake.shake`) on the workspace
/// loaded in this process: the modules given (else the default targets' roots), the workspace's
/// builds checked up to date unless `--force` (`checkNoBuild`), Lean's search path set to the
/// workspace's, then `Shake.run` with its source search path. Its exit code; `None` for a command
/// line the loader declines.
fn shake_cmd(list: &[String]) -> Option<u32> {
    let inv = parse(list)?;
    if inv.command != "shake" {
        return None;
    }
    // As Lake processes the options: `-U`'s deprecation, then `--add-downstream` twice.
    if inv.deprecated_u {
        let w = "the '-U' shorthand for '--update' is deprecated";
        out_stream_log_entry(&Obj::boxed(1), &entry(2, w), 1, 0);
    }
    if inv.shake_twice {
        return Some(main_error(
            "at most one of `--add-downstream` and `--add-public-downstream` can be used, and only once",
        ));
    }
    let cfg = load_config(&inv, &inv.rest)?;
    let Ok(ws) = load_workspace(cfg, &recording_logger(inv.out_lv(), inv.ansi)) else {
        return Some(1);
    };
    let to_name =
        |s: &str| lean_calls::init::meta::defs::string_to_name(LString::new(s)).into_obj();
    let mods: Vec<Obj> = if inv.targets.is_empty() {
        ws_default_target_roots(&ws).iter().cloned().collect()
    } else {
        inv.targets.iter().map(|m| to_name(m)).collect()
    };
    if mods.is_empty() {
        return Some(main_error(
            "no modules specified and there are no applicable default targets",
        ));
    }
    // `Shake.Args`: `mods`, `onlyMods`, `addDownstream?` (an `Import`: `module`, then the bytes
    // `importAll`, `isExported`, `isMeta`), then its nine bytes.
    let add_downstream = match &inv.add_downstream {
        None => none(),
        Some((m, public)) => some(
            Obj::new_ctor(0, [to_name(m)], 3)
                .u8(0, 0)
                .u8(1, u8::from(*public))
                .u8(2, 0)
                .finish(),
        ),
    };
    let only: Vec<Obj> = inv.only_mods.iter().map(|m| to_name(m)).collect();
    let mut args = Obj::new_ctor(
        0,
        [
            LArray::from_vec(mods).into_obj(),
            LArray::from_vec(only).into_obj(),
            add_downstream,
        ],
        9,
    );
    for (i, f) in inv.shake_flags.iter().enumerate() {
        args = args.u8(i, u8::from(*f));
    }
    let args = args.finish();
    if !inv.shake_flags[4] {
        let specs = match parse_target_specs(&ws, &string_list(&[])) {
            Ok(s) => s,
            Err(e) => return Some(main_error(cli_error_to_string(e).as_str())),
        };
        let build = build_specs_pap(specs.into_obj()).into_obj();
        if !ws_check_no_build(Obj::boxed(0), ws.clone(), build) {
            return Some(main_error(
                "there are out of date oleans; run `lake build` or fetch them from a cache first",
            ));
        }
    }
    drop(st_ref_put(
        SEARCH_PATH_REF.get(),
        ws_augmented_lean_path(&ws),
    ));
    match shake_run(args, ws_augmented_lean_src_path(&ws)) {
        Ok(rc) => Some(rc),
        Err(e) => Some(main_error(
            slean_init::system::init::system::io_error::to_string(e).as_str(),
        )),
    }
}

lean_obj::import! {
    /// `Lake.querySpecs specs fmt`, partially applied (`FetchM`).
    pap fn query_specs_pap(specs: Obj, fmt: Obj) -> Closure = "l_Lake_querySpecs___boxed" / 9;
    /// `repr (i : ElanInstall)` (the derived instance's; the precedence unused).
    fn repr_elan_install(x: Obj, prec: &Nat) -> Obj = "l_Lake_instReprElanInstall_repr";
    /// `repr (i : LeanInstall)`.
    fn repr_lean_install(x: Obj, prec: &Nat) -> Obj = "l_Lake_instReprLeanInstall_repr";
    /// `repr (i : LakeInstall)`.
    fn repr_lake_install(x: Obj, prec: &Nat) -> Obj = "l_Lake_instReprLakeInstall_repr";
}

lean_obj::global! {
    /// `Lean.githash`: the commit this Lake was built from.
    pub static LEAN_GITHASH: LString = "l_Lean_githash";
}

/// `IO.println s` on Lean's standard output.
fn println(s: &str) {
    let out = lean_calls::init::system::io::get_stdout();
    drop(slean_init::system::init::system::io::stream_put_str_ln(
        out,
        LString::new(s),
    ));
}

/// spec 031 FR50: `lake query [<target>...]` (Lake/CLI/Main.lean's `lake.query`) on the workspace
/// loaded in this process: the targets' specifications parsed, built with `querySpecs` in the
/// output format (`--json`/`-J`, else text) under `mkBuildConfig opts` (its log on standard
/// error), each result printed on its line. Its exit code; `None` for a command line the loader
/// declines.
fn query_cmd(list: &[String]) -> Option<u32> {
    let inv = parse(list)?;
    if inv.command != "query" {
        return None;
    }
    if inv.deprecated_u {
        let w = "the '-U' shorthand for '--update' is deprecated";
        out_stream_log_entry(&Obj::boxed(1), &entry(2, w), 1, 0);
    }
    let cfg = load_config(&inv, &inv.rest)?;
    let Ok(ws) = load_workspace(cfg, &recording_logger(inv.out_lv(), inv.ansi)) else {
        return Some(1);
    };
    let specs = match parse_target_specs(&ws, &string_list(&inv.targets)) {
        Ok(s) => s,
        Err(e) => return Some(main_error(cli_error_to_string(e).as_str())),
    };
    // `OutFormat`: `text` (0), `json` (1).
    let build = query_specs_pap(specs.into_obj(), Obj::boxed(usize::from(inv.json))).into_obj();
    match workspace_run_build(Obj::boxed(0), ws, build, setup_file_config(&inv)) {
        Ok(results) => {
            for r in LArray::<LString>::cast_ref(&results).iter() {
                println(r.as_str());
            }
            Some(0)
        }
        Err(e) => Some(main_error(
            slean_init::system::init::system::io_error::to_string(e).as_str(),
        )),
    }
}

/// spec 031 FR51: `lake self-check` (Lake/CLI/Main.lean's `verifyInstall`): the installations
/// `findInstall?` detects, each `repr`'d (`Option`'s: `none`, or `some` and the structure), then
/// Lake's errors for a missing Lean or Lake installation or a Lean commit other than Lake's. Its
/// exit code; `None` for a command line the loader declines.
fn self_check_cmd(list: &[String]) -> Option<u32> {
    let inv = parse(list)?;
    if inv.command != "self-check" {
        return None;
    }
    if inv.deprecated_u {
        let w = "the '-U' shorthand for '--update' is deprecated";
        out_stream_log_entry(&Obj::boxed(1), &entry(2, w), 1, 0);
    }
    if !inv.targets.is_empty() {
        return Some(main_error(&format!(
            "unexpected arguments: {}",
            inv.targets.join(" ")
        )));
    }
    // `(elan?, lean?, lake?)`: nested pairs.
    let installs = find_install_q();
    let c = installs.ctor().expect("a Prod");
    let elan = c.field(0).clone();
    let rest = c.field(1).ctor().expect("a Prod");
    let (lean, lake) = (rest.field(0).clone(), rest.field(1).clone());
    let pretty = |f: Obj| -> String {
        let f = lean_types::init::data::format::basic::Format::from_obj(f);
        let w = slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get();
        slean_init::core_data::init::data::format::basic::pretty(
            f,
            w,
            Nat::from_u64(0),
            Nat::from_u64(0),
        )
        .as_str()
        .to_string()
    };
    // `Option.repr`: `none`, or `Repr.addAppParen ("some " ++ reprArg a) prec` (no parentheses at
    // precedence 0).
    let repr_q = |x: &Obj, repr: fn(Obj, &Nat) -> Obj| -> String {
        match x.ctor() {
            None => "none".to_string(),
            Some(s) => format!(
                "some {}",
                pretty(repr(s.field(0).clone(), &Nat::from_u64(1024)))
            ),
        }
    };
    println(&format!("Elan:\n{}", repr_q(&elan, repr_elan_install)));
    println(&format!("Lean:\n{}", repr_q(&lean, repr_lean_install)));
    println(&format!("Lake:\n{}", repr_q(&lake, repr_lake_install)));
    let Some(lean) = lean.ctor().map(|s| s.field(0).clone()) else {
        return Some(main_error("could not detect a Lean installation"));
    };
    if lake.ctor().is_none() {
        return Some(main_error(
            "could not detect the configuration of the Lake installation",
        ));
    }
    // `LeanInstall.githash` (field 1).
    let gh = LString::cast_ref(lean.ctor().expect("a LeanInstall").field(1)).clone();
    let lean_gh = LEAN_GITHASH.get();
    if gh.as_str() != lean_gh.as_str() {
        let got = if gh.as_str().is_empty() {
            "nothing"
        } else {
            gh.as_str()
        };
        return Some(main_error(&format!(
            "expected Lean commit {}, but got {got}",
            lean_gh.as_str()
        )));
    }
    Some(0)
}

/// spec 031 FR34: `ws.runLakeT do ws.packages.forM (·.runPostUpdateHooks)` (Lake/Load/Resolve.lean)
/// on the workspace an update's command line `args` loads from its new manifest: each package's
/// hooks after `<package>: running post-update hooks`, each hook's log replayed. Its exit code.
fn post_update_hooks(args: &[String]) -> u32 {
    // The update's options with `build` for its command: the same load.
    let mut seen_command = false;
    let line: Vec<String> = args
        .iter()
        .filter_map(|a| {
            if a.starts_with('-') || a.is_empty() {
                Some(a.clone())
            } else if !seen_command {
                seen_command = true;
                Some("build".to_string())
            } else {
                None
            }
        })
        .collect();
    let Some(inv) = parse(&line) else {
        return 1;
    };
    let Some(cfg) = load_config(&inv, &inv.rest) else {
        return 1;
    };
    let Ok(ws) = load_workspace(cfg, &recording_logger(inv.out_lv(), inv.ansi)) else {
        return 1;
    };
    let packages = ws.ctor().expect("a Workspace").field(4).clone();
    for pkg in LArray::<Obj>::cast_ref(&packages).iter() {
        let hooks = LArray::<Obj>::cast_ref(pkg.ctor().expect("a Package").field(20));
        if hooks.is_empty() {
            continue;
        }
        let msg = format!(
            "{}: running post-update hooks",
            package_pretty_name(pkg.clone()).as_str()
        );
        out_stream_log_entry(&Obj::boxed(1), &entry(1, &msg), inv.out_lv(), inv.ansi);
        for hook in hooks.iter() {
            // `hook.get.fn pkg : LakeT LogIO PUnit`, run with the workspace as its context, an
            // empty log and the world.
            let f = Closure::from_obj(hook.clone());
            let r = f.apply(vec![
                pkg.clone(),
                ws.clone(),
                LArray::<Obj>::new().into_obj(),
                Obj::boxed(0),
            ]);
            let Some(c) = r.ctor() else {
                return 1;
            };
            replay_log(c.field(1), inv.out_lv(), inv.ansi);
            if c.tag() != 0 {
                return 1;
            }
        }
    }
    0
}

impl slean_build::lake::offer::Session for Loaded {
    fn probes(&mut self, request: &str, build: bool) -> String {
        crate::probe::probes(&self.ws, request, build)
    }

    fn lake_runs(self: Box<Self>) -> i32 {
        let Loaded { inv, ws, setup } = *self;
        let code = match setup {
            None => build_loaded(&inv, ws),
            Some(s) => setup_build(&inv, ws, s),
        };
        code as i32
    }
}

/// Loads `lake <args>`'s workspace and describes it, or runs the command another way: its exit
/// code then. A command line the loader declines goes to Lake's own CLI; a failed load printed its
/// errors.
fn load(args: &[String]) -> Result<(String, Loaded), u32> {
    let Some(inv) = parse(args).filter(|i| matches!(i.command.as_str(), "build" | "setup-file"))
    else {
        return Err(lake_cli(string_list(args)));
    };
    // `-U`'s deprecation, logged as its option is processed (`MainM`'s logger).
    if inv.deprecated_u {
        let w = "the '-U' shorthand for '--update' is deprecated";
        out_stream_log_entry(&Obj::boxed(1), &entry(2, w), 1, 0);
    }
    // Before anything is loaded: Lake's own CLI says what is wrong with the root or the
    // installation.
    let Some(cfg) = load_config(&inv, &inv.rest) else {
        return Err(lake_cli(string_list(&inv.rest)));
    };
    let setup = if inv.command == "setup-file" {
        Some(setup_file_args(&inv, &cfg, args)?)
    } else {
        None
    };
    LOGGED.store(false, std::sync::atomic::Ordering::Relaxed);
    let Ok(ws) = load_workspace(cfg, &recording_logger(inv.out_lv(), inv.ansi)) else {
        // `MainM.runLoggerIO`: the logger printed the errors; `setupFile` says more.
        if setup.is_some() {
            eprint("Failed to load the Lake workspace.\n");
        }
        return Err(1);
    };
    let quiet = !LOGGED.load(std::sync::atomic::Ordering::Relaxed);
    let header = setup.as_ref().and_then(|s| s.header.clone());
    let text = crate::describe::description(&ws, header, quiet);
    Ok((text, Loaded { inv, ws, setup }))
}

/// `setupFile`'s configuration (`mkBuildConfig opts`: `out` standard error, no success line).
fn setup_file_config(inv: &Invocation) -> Obj {
    let cfg = build_config(inv, None);
    let c = cfg.ctor().expect("a BuildConfig");
    let log_cfg = Obj::new_ctor(0, [Obj::boxed(1)], 3)
        .u8(0, inv.fail_lv)
        .u8(1, inv.out_lv())
        .u8(2, inv.ansi)
        .finish();
    let fields = [
        log_cfg,
        c.field(1).clone(),
        c.field(2).clone(),
        c.field(3).clone(),
        c.field(4).clone(),
    ];
    let mut b = Obj::new_ctor(0, fields, 6);
    for i in 0..5 {
        b = b.u8(i, c.u8(i));
    }
    b.u8(5, 0).finish()
}

/// `IO.eprint msg`: what `setupFile` prints on its failures, as it is (no log entry).
fn eprint(msg: &str) {
    use std::io::Write as _;
    let mut e = std::io::stderr();
    let _ = e.write_all(msg.as_bytes());
    let _ = e.flush();
}

/// `lake setup-file <file> [header]` before the load (Lake/CLI/Main.lean's `setupFile`, then
/// Lake/CLI/Serve.lean's `setupFile`): the file resolved and the header read (`-`: a line of
/// standard input). The cases `setupFile` answers without loading (no configuration file, the
/// file is the configuration file, `LAKE_INVALID_CONFIG`) go to Lake's own CLI before anything is
/// read; `Err` is that run's exit code, or a header's error.
fn setup_file_args(inv: &Invocation, cfg: &Obj, args: &[String]) -> Result<Setup, u32> {
    let (file, header) = match inv.targets.as_slice() {
        [f] => (f.clone(), None),
        [f, h] => (f.clone(), Some(h.clone())),
        _ => return Err(lake_cli(string_list(args))),
    };
    let file_path = resolve_path(path(&file));
    // `LoadConfig.configFile` (field 8).
    let config_file = cfg.ctor().expect("a LoadConfig").field(8).clone();
    let config_file = real_config_file(FilePath::from_obj(config_file));
    use lean_types::init::system::file_path::FilePathApi as Fp;
    let config_str = Fp::to_string(&config_file).clone();
    if config_str.as_str().is_empty()
        || config_str.as_str() == Fp::to_string(&file_path).as_str()
        || std::env::var_os("LAKE_INVALID_CONFIG").is_some()
    {
        return Err(lake_cli(string_list(args)));
    }
    let header = match header {
        None => None,
        Some(h) => {
            let h = if h == "-" {
                let mut line = String::new();
                if let Err(e) = std::io::stdin().read_line(&mut line) {
                    return Err(main_error(&e.to_string()));
                }
                line
            } else {
                h
            };
            let parsed = slean_data::data::json_parse::parse(LString::new(&h)).into_obj();
            let p = parsed.ctor().expect("an Except");
            // `Except`: `error` is constructor 0, `ok` 1.
            let r = if p.tag() == 0 {
                Err(LString::cast_ref(p.field(0)).as_str().to_string())
            } else {
                let r = module_header_from_json(
                    lean_types::lean::data::json::basic::Json::from_obj(p.field(0).clone()),
                );
                let rc = r.ctor().expect("an Except");
                if rc.tag() == 0 {
                    Err(LString::cast_ref(rc.field(0)).as_str().to_string())
                } else {
                    Ok(rc.field(0).clone())
                }
            };
            match r {
                Ok(h) => Some(h),
                Err(e) => return Err(main_error(&format!("failed to parse header JSON: {e}"))),
            }
        }
    };
    Ok(Setup {
        file,
        path: file_path,
        header,
    })
}

/// The rest of `setupFile` on the loaded workspace: the file's imports built
/// (`setupServerModule`) and its `ModuleSetup` printed. Its exit code.
fn setup_build(inv: &Invocation, ws: Obj, s: Setup) -> u32 {
    let header = s.header.map_or_else(none, some);
    let (name, fp) = (
        lean_obj::Shared::new(LString::new(&s.file).into_obj()),
        lean_obj::Shared::new(s.path.into_obj()),
    );
    let header = lean_obj::Shared::new(header);
    let build = Closure::from_fn(7, move |a| {
        setup_server_module(
            LString::from_obj(name.get().clone()),
            FilePath::from_obj(fp.get().clone()),
            header.get().clone(),
            a[0].clone(),
            &a[1],
            &a[2],
            &a[3],
            &a[4],
            a[5].clone(),
        )
    })
    .into_obj();
    match workspace_run_build(Obj::boxed(0), ws, build, setup_file_config(inv)) {
        Ok(setup) => {
            use std::io::Write as _;
            let json = slean_data::data::json::compress(module_setup_to_json(setup));
            let mut out = std::io::stdout();
            let _ = writeln!(out, "{}", json.as_str());
            let _ = out.flush();
            0
        }
        Err(_) => {
            eprint("Failed to build module dependencies.\n");
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|a| a.to_string()).collect()
    }

    /// spec 031 FR25, FR35: the loader takes `lake build …`: the options that shape the load and
    /// the build read, the targets kept.
    #[test]
    fn the_loader_reads_the_load_and_the_build() {
        let inv = parse(&s(&[
            "-d",
            "w",
            "-R",
            "-q",
            "--no-ansi",
            "--wfail",
            "build",
            "Foo",
            "--no-build",
            "Bar:shared",
        ]))
        .expect("taken");
        assert_eq!(inv.root_dir, "w");
        assert!(inv.reconfigure && inv.no_build);
        assert_eq!((inv.verbosity, inv.out_lv(), inv.ansi), (0, 2, 2));
        assert_eq!(inv.fail_lv, 2);
        assert_eq!(inv.targets, s(&["Foo", "Bar:shared"]));
        assert_eq!(
            inv.rest,
            s(&[
                "-d",
                "w",
                "-R",
                "-q",
                "--no-ansi",
                "--wfail",
                "build",
                "Foo",
                "--no-build",
                "Bar:shared"
            ])
        );
        let v = parse(&s(&["build", "--log-level", "warn", "-v"])).expect("taken");
        assert_eq!(v.out_lv(), 2);
        let u = parse(&s(&["-U", "build", "--old"])).expect("taken");
        assert!(u.update_deps && u.deprecated_u && u.old_mode);
        let u = parse(&s(&["--update", "build"])).expect("taken");
        assert!(u.update_deps && !u.deprecated_u && !u.old_mode);
        let o = parse(&s(&["build", "-o", "out.json", "--package", "dep"])).expect("taken");
        assert_eq!(
            (o.outputs_file.as_deref(), o.package.as_deref()),
            (Some("out.json"), Some("dep"))
        );
        // Lake's attached forms: `--long=arg`, `-x=arg`.
        let e = parse(&s(&[
            "build",
            "-o=out.json",
            "--package=dep",
            "--log-level=warn",
        ]))
        .expect("taken");
        assert_eq!(
            (e.outputs_file.as_deref(), e.package.as_deref(), e.out_lv()),
            (Some("out.json"), Some("dep"), 2)
        );
    }

    /// spec 031 FR25, FR35: a command line the loader would not run exactly as Lake does (an
    /// unknown option or log level, another command, none) stays Lake's; `-K` is read,
    /// attached or not.
    #[test]
    fn the_loader_declines_what_it_would_run_differently() {
        assert!(parse(&s(&["--zzz", "build"])).is_none());
        assert!(parse(&s(&["build", "--log-level", "loud"])).is_none());
        assert!(parse(&s(&["serve"])).is_none());
        // `setup-file`: its file and header are the command's arguments.
        let sf = parse(&s(&["setup-file", "F.lean", "-"])).expect("taken");
        assert_eq!(
            (sf.command.as_str(), sf.targets.clone()),
            ("setup-file", s(&["F.lean", "-"]))
        );
        assert!(parse(&s(&["-q"])).is_none());
        let inv = parse(&s(&["-Kenv=dev", "-K", "flag", "build"])).expect("taken");
        assert_eq!(
            inv.config_opts,
            vec![("env".into(), "dev".into()), ("flag".into(), String::new())]
        );
    }
}
