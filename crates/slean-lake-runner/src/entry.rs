//! `lake --slean-describe=<dir> build …` and `lake --slean-describe=<dir> setup-file …` answered
//! by the runner (spec 031 FR14, FR25, FR26; the coordinator's Step 2B): the workspace loaded
//! with Lake's own exported loader (`Lake.loadWorkspace`, whichever code Lake's is: slean-lake's
//! ports or Lake compiled from its IR, spec 002 FR30), described ([`crate::describe`]) and
//! offered to slean's native build ([`crate::offer`]), slean's probe requests answered from
//! Lake's exported functions too ([`crate::probe`]). Lake's stock CLI knows no
//! `--slean-describe`, so this entry is what lets it run Lake's own code everywhere else.
//!
//! The workspace is loaded once, as Lake's `build` loads it: its log printed as it comes (on
//! standard error, at the options' level and ANSI mode), and whether it logged anything recorded
//! (FR26). A failed load exits with 1, its errors printed. When slean builds (`native`), the
//! entry exits with 254; otherwise it runs the rest of Lake's command itself on the loaded
//! workspace (Lake/CLI/Main.lean's `build` after `loadWorkspace`: `parseTargetSpecs`, the
//! empty-targets warning, the buildable check, `Workspace.runBuild (buildSpecs specs)`;
//! Serve.lean's `setupFile`: `Workspace.runBuild (setupServerModule …)` and the `ModuleSetup`
//! printed), so a load's side effects (a manifest written, dependencies cloned) and its messages
//! happen once.
//!
//! On v4.35 and v4.36 every offer goes through the entry (Lake's own CLI, which runs there, does
//! not know `--slean-describe`). It declines (`None`) a command line it does not run exactly as
//! Lake would, another command or an option it does not know, which goes to Lake's own CLI
//! without the offer.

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

/// The option that makes a command line the offer's (`slean_build::lake::offer::OPTION`).
pub const OPTION: &str = "--slean-describe";

/// What the entry needs from a command line: the offer's directory, the options that shape the
/// load and the build, the targets, and the command line without the offer.
#[derive(Debug, Default, PartialEq)]
pub struct Invocation {
    pub dir: String,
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
    /// `build` or `setup-file`.
    pub command: String,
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
const PLAIN_LONG: [&str; 8] = [
    "--text",
    "--json",
    "--offline",
    "--no-overwrite",
    "--force-overwrite",
    "--no-cdn",
    "--olean",
    "-J",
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
/// (Lake/Util/Cli.lean): `--long=arg` and `"--long arg"`, `-x=arg` and `"-x arg"`. The offer's
/// own `--slean-describe=<dir>` stays whole, and nothing after `--` is touched.
fn split_options(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--" {
            out.push(a.clone());
            out.extend(it.by_ref().cloned());
            break;
        }
        let split = if a.starts_with("--slean-describe") {
            None
        } else if a.starts_with("--") {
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

/// The command line without the offer (`--slean-describe=<dir>`, or the option then its
/// argument), every other argument as given; nothing after `--` is touched.
pub fn without_offer(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--" {
            out.push(a.clone());
            out.extend(it.by_ref().cloned());
            break;
        }
        if a.starts_with("--slean-describe=") {
            continue;
        }
        if a == OPTION {
            let _ = it.next();
            continue;
        }
        out.push(a.clone());
    }
    out
}

/// Parses `lake --slean-describe=<dir> build …` (`None` when the entry declines it): the command
/// must be `build`, and every option one whose effect the entry reproduces.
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
    let mut dir = None;
    while let Some(a) = it.next() {
        if let Some(d) = a.strip_prefix("--slean-describe=") {
            dir = Some(d.to_string());
            continue;
        }
        if a == OPTION {
            dir = Some(it.next()?.clone());
            continue;
        }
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
            o if PLAIN_LONG.contains(&o) => {}
            o if o.starts_with('-') && o.len() > 1 => return None,
            _ if command.is_none() => command = Some(a.clone()),
            _ => inv.targets.push(a.clone()),
        }
    }
    inv.dir = dir?;
    inv.command = command?;
    matches!(inv.command.as_str(), "build" | "setup-file").then_some(inv)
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

/// The entry, `main`'s way (`args`: Lake's command line, a `List String`): `lake args` itself
/// when the entry declines the command line, else the load, the offer, and `254` when slean
/// builds or the rest of Lake's `build`. Its exit code (a boxed `UInt32`).
pub fn main(args: Obj) -> Result<Obj, Obj> {
    let mut list = Vec::new();
    let mut l = &args;
    while let Some(c) = l.ctor() {
        list.push(LString::cast_ref(c.field(0)).as_str().to_string());
        l = c.field(1);
    }
    Ok(Obj::boxed(run(&list, args) as usize))
}

fn run(list: &[String], args: Obj) -> u32 {
    let Some(inv) = parse(list) else {
        // A command line the entry declines goes to Lake's own CLI without the offer, which Lake
        // does not know (stock Lake's CLI rejects the option): Lake runs the command itself, and
        // its exit code (never the offer's 254) tells the build so.
        return lake_cli(string_list(&without_offer(list)));
    };
    // `-U`'s deprecation, logged as its option is processed (`MainM`'s logger).
    if inv.deprecated_u {
        let w = "the '-U' shorthand for '--update' is deprecated";
        out_stream_log_entry(&Obj::boxed(1), &entry(2, w), 1, 0);
    }
    // Before anything is loaded: Lake's own CLI says what is wrong with the root or the
    // installation.
    let Some(cfg) = load_config(&inv, &inv.rest) else {
        return lake_cli(string_list(&inv.rest));
    };
    if inv.command == "setup-file" {
        return setup_file(&inv, cfg, args);
    }
    LOGGED.store(false, std::sync::atomic::Ordering::Relaxed);
    let Ok(ws) = load_workspace(cfg, &recording_logger(inv.out_lv(), inv.ansi)) else {
        // `MainM.runLoggerIO`: the logger printed the errors.
        return 1;
    };
    let quiet = !LOGGED.load(std::sync::atomic::Ordering::Relaxed);
    let dir = path(&inv.dir);
    let probes = |req: &str, build: bool| Some(crate::probe::probes(&ws, req, build));
    match crate::offer::slean_describe(&ws, &dir, None, quiet, probes) {
        Ok(crate::offer::Verdict::Native) => 254,
        Ok(crate::offer::Verdict::Lake) => build_loaded(&inv, ws),
        Err(e) => main_error(slean_init::system::init::system::io_error::to_string(e).as_str()),
    }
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

/// `lake setup-file <file> [header]` (Lake/CLI/Main.lean's `setupFile`, then
/// Lake/CLI/Serve.lean's `setupFile`): the header read (`-`: a line of standard input), the
/// workspace loaded once and offered, else the file's imports built (`setupServerModule`) and its
/// `ModuleSetup` printed. The cases `setupFile` answers without loading (no configuration file,
/// the file is the configuration file, `LAKE_INVALID_CONFIG`) are declined before anything is
/// read.
fn setup_file(inv: &Invocation, cfg: Obj, args: Obj) -> u32 {
    let (file, header) = match inv.targets.as_slice() {
        [f] => (f.clone(), None),
        [f, h] => (f.clone(), Some(h.clone())),
        _ => return lake_cli(args),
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
        return lake_cli(args);
    }
    let header = match header {
        None => None,
        Some(h) => {
            let h = if h == "-" {
                let mut line = String::new();
                if let Err(e) = std::io::stdin().read_line(&mut line) {
                    return main_error(&e.to_string());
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
                Err(e) => return main_error(&format!("failed to parse header JSON: {e}")),
            }
        }
    };
    LOGGED.store(false, std::sync::atomic::Ordering::Relaxed);
    let Ok(ws) = load_workspace(cfg, &recording_logger(inv.out_lv(), inv.ansi)) else {
        eprint("Failed to load the Lake workspace.\n");
        return 1;
    };
    let quiet = !LOGGED.load(std::sync::atomic::Ordering::Relaxed);
    let probes = |req: &str, build: bool| Some(crate::probe::probes(&ws, req, build));
    let offered = crate::offer::slean_describe(&ws, &path(&inv.dir), header.clone(), quiet, probes);
    // `discard <| (sleanDescribe ws dir header?).toBaseIO`: only `native` stops here.
    if let Ok(crate::offer::Verdict::Native) = offered {
        return 254;
    }
    let header = header.map_or_else(none, some);
    let (name, fp) = (
        lean_obj::Shared::new(LString::new(&file).into_obj()),
        lean_obj::Shared::new(file_path.into_obj()),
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

    /// spec 031 FR25: a command line the entry declines reaches Lake's own CLI without the offer,
    /// in either form, the rest as given and nothing after `--` touched.
    #[test]
    fn a_declined_command_line_loses_only_the_offer() {
        assert_eq!(
            without_offer(&s(&["--slean-describe=/d", "build", "--zzz", "A"])),
            s(&["build", "--zzz", "A"])
        );
        assert_eq!(
            without_offer(&s(&["-v", "--slean-describe", "/d", "serve"])),
            s(&["-v", "serve"])
        );
        assert_eq!(
            without_offer(&s(&[
                "--slean-describe=/d",
                "env",
                "--",
                "--slean-describe=/x"
            ])),
            s(&["env", "--", "--slean-describe=/x"])
        );
    }

    /// spec 031 FR25: the entry takes `lake --slean-describe=<dir> build …`: the options that shape
    /// the load and the build read, the targets kept, the offer taken out.
    #[test]
    fn the_entry_reads_the_load_and_the_build() {
        let inv = parse(&s(&[
            "--slean-describe=/tmp/d",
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
        assert_eq!(inv.dir, "/tmp/d");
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
        let v = parse(&s(&[
            "--slean-describe=/d",
            "build",
            "--log-level",
            "warn",
            "-v",
        ]))
        .expect("taken");
        assert_eq!(v.out_lv(), 2);
        let u = parse(&s(&["--slean-describe=/d", "-U", "build", "--old"])).expect("taken");
        assert!(u.update_deps && u.deprecated_u && u.old_mode);
        let u = parse(&s(&["--slean-describe=/d", "--update", "build"])).expect("taken");
        assert!(u.update_deps && !u.deprecated_u && !u.old_mode);
        let o = parse(&s(&[
            "--slean-describe=/d",
            "build",
            "-o",
            "out.json",
            "--package",
            "dep",
        ]))
        .expect("taken");
        assert_eq!(
            (o.outputs_file.as_deref(), o.package.as_deref()),
            (Some("out.json"), Some("dep"))
        );
        // Lake's attached forms: `--long=arg`, `-x=arg`.
        let e = parse(&s(&[
            "--slean-describe=/d",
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

    /// spec 031 FR25: a command line the entry would not run exactly as Lake does (an
    /// unknown option or log level, another command, no offer) stays Lake's; `-K` is read,
    /// attached or not.
    #[test]
    fn the_entry_declines_what_it_would_run_differently() {
        assert!(parse(&s(&["--slean-describe=/d", "--zzz", "build"])).is_none());
        assert!(parse(&s(&["--slean-describe=/d", "build", "--log-level", "loud"])).is_none());
        assert!(parse(&s(&["--slean-describe=/d", "serve"])).is_none());
        // `setup-file`: its file and header are the command's arguments.
        let sf = parse(&s(&["--slean-describe=/d", "setup-file", "F.lean", "-"])).expect("taken");
        assert_eq!(
            (sf.command.as_str(), sf.targets.clone()),
            ("setup-file", s(&["F.lean", "-"]))
        );
        assert!(parse(&s(&["build"])).is_none());
        let inv = parse(&s(&[
            "--slean-describe=/d",
            "-Kenv=dev",
            "-K",
            "flag",
            "build",
        ]))
        .expect("taken");
        assert_eq!(
            inv.config_opts,
            vec![("env".into(), "dev".into()), ("flag".into(), String::new())]
        );
    }
}
