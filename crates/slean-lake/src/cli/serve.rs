//! Port of Lake's `Lake.CLI.Serve` (`src/lake/Lake/CLI/Serve.lean`): `lake serve`, the Lean
//! language server started with the loaded workspace's environment (or plain `lean --server`
//! when the configuration has errors), and `setup-file`, which builds a file's imports for the
//! server (with slean's `sleanDescribe` offer of the workspace). Lake code is not under a
//! heartbeat budget.
//!
//! Layouts: `Lake.Env` holds `lean` (`LeanInstall`) at 1, whose `lean` (the `lean` binary) is
//! field 7; a `Workspace` holds its packages at 4 (the root first); `OutStream.stderr` is the
//! scalar 1; `LogLevel.info` is 1 and `AnsiMode.auto` 0; a `Log` is its entries array (a
//! single-field structure).

#![forbid(unsafe_code)]

use lean_calls::init::system::io::eprintln_aux as eprintln;
use lean_obj::closure::{Closure, est_out};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi, StdioConfig, StdioConfigApi};
use lean_types::init::system::io_error::Error as IoError;

lean_obj::import! {
    /// `Lake.loadWorkspace` (LoggerIO)
    fn load_workspace(cfg: Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_loadWorkspace";
    /// `Lake.LoggerIO.captureLog` (BaseIO: the result and the log)
    fn capture_log(erased: Obj, x: Obj) -> Obj = "l_Lake_LoggerIO_captureLog";
    /// `Lake.OutStream.logEntry`
    fn out_stream_log_entry(out: &Obj, e: &Obj, min_lv: u8, ansi: u8) -> Obj = "l_Lake_OutStream_logEntry";
    /// `Lake.Log.toString`
    fn log_to_string(log: &Obj) -> LString = "l_Lake_Log_toString";
    /// `Lake.Workspace.augmentedEnvVars`
    fn augmented_env_vars(ws: Obj) -> Obj = "l_Lake_Workspace_augmentedEnvVars";
    /// `Lake.Package.moreGlobalServerArgs`
    fn more_global_server_args(pkg: &Obj) -> LArray<LString> = "l_Lake_Package_moreGlobalServerArgs";
    /// `Lake.Env.baseVars`
    fn env_base_vars(env: Obj) -> LArray<Obj> = "l_Lake_Env_baseVars";
    /// `IO.Process.spawn`
    fn spawn(args: SpawnArgs) -> Result<Obj, IoError> = "lean_io_process_spawn";
    /// `IO.Process.Child.wait`
    fn child_wait(cfg: &Obj, child: &Obj) -> Result<Obj, IoError> = "lean_io_process_child_wait";


}

/// `Lake.invalidConfigEnvVar`, as a Rust constant.
const INVALID_CONFIG_ENV_VAR: &str = "LAKE_INVALID_CONFIG";

/// `Lake.invalidConfigEnvVar`: set when `lake serve` falls back to plain `lean --server`.
pub fn invalid_config_env_var() -> LString {
    LString::new(INVALID_CONFIG_ENV_VAR)
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

/// `Lake.serve config args`: the server's exit code.
pub fn serve(config: Obj, args: &LArray<LString>) -> Result<u32, IoError> {
    let cfg = lean_obj::Shared::new(config.clone());
    let action = Closure::from_fn(2, move |a| {
        est_out(load_workspace(cfg.get().clone(), &a[0]))
    });
    let captured = capture_log(Obj::boxed(0), action.into_obj());
    let (ws, log) = (field(&captured, 0), field(&captured, 1));
    // `log.replay (logger := MonadLog.stderr)`: entries at `info` and above, ANSI when stderr
    // is a terminal.
    for e in LArray::<Obj>::cast_ref(log).iter() {
        out_stream_log_entry(&Obj::boxed(1), e, 1, 0);
    }
    let env = field(&config, 0).clone();
    let (extra_env, more) = match LOption::<Obj>::cast_ref(ws).get() {
        Some(ws) => {
            let root = LArray::<Obj>::cast_ref(field(ws, 4))
                .get(0)
                .expect("a workspace has its root")
                .clone();
            (
                augmented_env_vars(ws.clone()),
                more_global_server_args(&root),
            )
        }
        None => {
            eprintln(LString::new(
                "warning: package configuration has errors, falling back to plain `lean --server`",
            ))?;
            let mut vars: Vec<Obj> = env_base_vars(env.clone()).iter().cloned().collect();
            let value = LOption::some(log_to_string(log).into_obj()).into_obj();
            vars.push(
                Obj::new_ctor(
                    0,
                    [LString::new(INVALID_CONFIG_ENV_VAR).into_obj(), value],
                    0,
                )
                .finish(),
            );
            (LArray::from_vec(vars).into_obj(), LArray::new())
        }
    };
    let lean = field(field(&env, 1), 7).clone();
    let mut server_args: Vec<LString> = vec![LString::new("--server")];
    server_args.extend(more.iter().cloned());
    server_args.extend(args.iter().cloned());
    let inherit = || lean_types::init::system::io::Stdio::Inherit;
    let spawn_args = SpawnArgs::mk(
        StdioConfig::mk(inherit(), inherit(), inherit()),
        LString::cast_ref(&lean).clone(),
        LArray::from_vec(server_args),
        LOption::none(),
        LArray::cast_ref(&extra_env).clone(),
        true,
        false,
    );
    let child = spawn(spawn_args)?;
    let code = child_wait(&Obj::boxed(0), &child)?;
    Ok(code.unbox().expect("a boxed UInt32 exit code") as u32)
}

/// A `Json.str` of a string object.
fn json_str(s: Obj) -> Obj {
    Obj::new_ctor(3, [s], 0).finish()
}

/// `Json.mkObj` of key/value pairs.
fn json_mk_obj(kvs: Vec<(&str, Obj)>) -> Obj {
    let list = kvs.into_iter().rev().fold(Obj::boxed(0), |tail, (k, v)| {
        let kv = Obj::new_ctor(0, [LString::new(k).into_obj(), v], 0).finish();
        Obj::new_ctor(1, [kv, tail], 0).finish()
    });
    slean_data::data::json::mk_obj(Value::cast_ref(&list)).into_obj()
}

/// `dir / name` (Lake's `joinRelative`).
fn join(
    dir: &lean_types::init::system::file_path::FilePath,
    name: &str,
) -> lean_types::init::system::file_path::FilePath {
    use lean_types::init::system::file_path::FilePathApi as _;
    crate::util::file_path::join_relative_port(
        dir.clone(),
        lean_types::init::system::file_path::FilePath::mk(LString::new(name)),
    )
}

/// The description `Lake.sleanDescribe ws dir header?` writes (slean's lean-patches/0071), as its
/// compressed JSON: when every package declares only targets a `lakefile.toml` can express
/// (libraries, executables, input files and directories) or custom `target`s (whose libraries
/// slean asks Lake to probe, [`slean_probes`]), the root's directory, the packages (directory,
/// configuration file, and the TOML `translate-config` writes) and the setup header; `None`
/// otherwise. A warm daemon's `lake build` takes it in-process (spec
/// 030 FR19), the child of `--slean-describe` through files ([`slean_describe`]).
pub fn slean_description(
    ws: &Obj,
    header_q: &lean_types::Option<lean_types::lean::setup::ModuleHeader>,
) -> Option<LString> {
    use crate::config::kinds::{
        input_dir_config_kind, input_file_config_kind, lean_exe_config_kind, lean_lib_config_kind,
    };
    let packages = LArray::<Obj>::cast_ref(field(ws, 4));
    let toml_kinds = [
        lean_lib_config_kind(),
        lean_exe_config_kind(),
        input_file_config_kind(),
        input_dir_config_kind(),
        // A custom `target` (spec 031 FR20): what needs it is probed below.
        <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous(),
    ];
    // `unless ws.packages.all (·.targetDecls.all (describable ·.kind)) do return`
    let not_toml = packages.iter().any(|pkg| {
        LArray::<Obj>::cast_ref(field(pkg, 15)).iter().any(|decl| {
            let kind = lean_types::init::prelude::Name::cast_ref(field(decl, 2));
            !toml_kinds.iter().any(|k| k == kind)
        })
    });
    if not_toml {
        return None;
    }
    // `ws.root` is the first package.
    let root_dir = field(packages.get(0).expect("the root package"), 4).clone();
    let pkgs: Vec<Obj> = packages
        .iter()
        .map(|pkg| {
            let table = crate::cli::translate_toml::package_mk_toml_config(
                pkg.clone(),
                crate::toml::value::table_empty(),
            );
            json_mk_obj(vec![
                ("dir", json_str(field(pkg, 4).clone())),
                ("configFile", json_str(field(pkg, 7).clone())),
                (
                    "toml",
                    json_str(crate::toml::value::pp_table(&table).into_obj()),
                ),
            ])
        })
        .collect();
    let header = match header_q.get() {
        None => Obj::boxed(0),
        Some(h) => {
            slean_env::derived::lean_inst_to_json_module_header_to_json(h.clone()).into_obj()
        }
    };
    let desc = json_mk_obj(vec![
        ("root", json_str(root_dir)),
        (
            "packages",
            Obj::new_ctor(4, [LArray::from_vec(pkgs).into_obj()], 0).finish(),
        ),
        ("header", header),
    ]);
    Some(slean_data::data::json::compress(Value::from_obj(desc)))
}

/// A `Json.bool`.
fn json_bool(b: bool) -> Obj {
    Obj::new_ctor(1, [], 1).u8(0, u8::from(b)).finish()
}

/// A `Json.arr`.
fn json_arr(v: Vec<Obj>) -> Obj {
    Obj::new_ctor(4, [LArray::from_vec(v).into_obj()], 0).finish()
}

/// Whether a library needs targets that only Lake evaluates (custom `target`s, spec 031 FR20):
/// its `needs` (its configuration's field 5), its `extraDepTargets`, or its package's
/// `extraDepTargets` (the `PackageConfig`'s field 2).
fn needs_lake_targets(pkg: &Obj, lib: &Obj) -> bool {
    !LArray::<Obj>::cast_ref(field(field(lib, 2), 5)).is_empty()
        || !crate::config::lean_lib::extra_dep_targets(lib).is_empty()
        || !LArray::<Obj>::cast_ref(field(field(pkg, 6), 2)).is_empty()
}

/// Lake's answer to slean's probe request (lean-patches/0071's `sleanProbes`, spec 031 FR20): the
/// request (`probe.txt`) names a library per line, its package's directory and its name separated
/// by a tab; the answer is a JSON array of each library's probe ([`probe_extra_dep`]) with the
/// directory. A library not found, or that needs no target only Lake evaluates, or whose package is
/// neither the root nor built (fetching its `extraDep` may download its build archive first,
/// `Package.maybeFetchBuildCache`), is `stale`: Lake's own build decides then.
pub fn slean_probes(ws: &Obj, request: &str) -> LString {
    let packages = LArray::<Obj>::cast_ref(field(ws, 4));
    let canonical = |p: &str| std::fs::canonicalize(p).ok();
    let mut out = Vec::new();
    for line in request.lines() {
        let Some((dir, lib_name)) = line.split_once('\t') else {
            continue;
        };
        let want = canonical(dir);
        let found = packages
            .iter()
            .find(|pkg| {
                want.is_some() && canonical(LString::cast_ref(field(pkg, 4)).as_str()) == want
            })
            .and_then(|pkg| {
                let built = crate::config::package::is_root(pkg)
                    || lean_calls::init::system::io::path_exists(
                        &crate::config::package::build_dir(pkg.clone()),
                    );
                crate::config::config_target::lean_libs(pkg.clone())
                    .iter()
                    .find(|lib| lib_name_string(lib) == lib_name)
                    .filter(|lib| built && needs_lake_targets(pkg, lib))
                    .cloned()
            });
        let (lib, probe) = match found {
            Some(lib) => (lib_name_string(&lib), probe_extra_dep(ws, &lib)),
            None => (lib_name.to_string(), stale_probe()),
        };
        let mut fields = vec![
            ("dir", json_str(LString::new(dir).into_obj())),
            ("lib", json_str(LString::new(&lib).into_obj())),
        ];
        fields.extend(probe);
        out.push(json_mk_obj(fields));
    }
    slean_data::data::json::compress(Value::from_obj(json_arr(out)))
}

/// A library's name as `Name.toString` writes it (escaped).
fn lib_name_string(lib: &Obj) -> String {
    lean_calls::init::data::to_string::name::to_string(
        lean_types::init::prelude::Name::cast_ref(field(lib, 1)).clone(),
        true,
    )
    .as_str()
    .to_string()
}

/// The probe of a library slean may not build natively.
fn stale_probe() -> Vec<(&'static str, Obj)> {
    vec![
        ("stale", json_bool(true)),
        (
            "trace",
            json_str(crate::build::trace::hex(crate::build::trace::NIL).into_obj()),
        ),
        ("jobs", json_arr(Vec::new())),
    ]
}

/// lean-patches/0071's probe of a library's `extraDep` (spec 031 FR20), as JSON fields: `stale`,
/// its `extraDep` trace's hash (hexadecimal), and each job the fetch registered (its caption,
/// `JobAction.verb`, and log as Lake's JSON entries). See
/// [`crate::build::run::workspace_slean_probe`].
fn probe_extra_dep(ws: &Obj, lib: &Obj) -> Vec<(&'static str, Obj)> {
    let info = lean_obj::Shared::new(crate::build::infos::lean_lib_extra_dep(lib.clone()));
    // `lib.extraDep.fetch`.
    let build = Closure::from_fn(7, move |a| {
        crate::build::fetch::build_info_fetch(
            info.get().clone(),
            a[0].clone(),
            LOption::<Obj>::cast_ref(&a[1]),
            &a[2],
            crate::build::job_m::Store::cast_ref(&a[3]),
            &a[4],
            a[5].clone(),
        )
    })
    .into_obj();
    let p = crate::build::run::workspace_slean_probe(ws.clone(), build);
    let pc = p.ctor().expect("a SleanProbe");
    // `SleanProbe`: `jobs`, then the bytes of `trace` and `stale`.
    let (jobs, trace, stale) = (pc.field(0), pc.u64(0), pc.u8(8) != 0);
    let jobs: Vec<Obj> = LArray::<Obj>::cast_ref(jobs)
        .iter()
        .map(|j| {
            // `(caption, verb, log)`.
            let (caption, rest) = (field(j, 0), field(j, 1));
            let (verb, log) = (field(rest, 0), field(rest, 1));
            // A `Log` is its array of entries.
            let log: Vec<Obj> = LArray::<Obj>::cast_ref(log)
                .iter()
                .map(|e| {
                    let c = e.ctor().expect("a LogEntry");
                    json_mk_obj(vec![
                        (
                            "level",
                            json_str(crate::util::log::level_to_string(c.u8(0)).into_obj()),
                        ),
                        ("message", json_str(c.field(0).clone())),
                    ])
                })
                .collect();
            json_mk_obj(vec![
                ("caption", json_str(caption.clone())),
                ("verb", json_str(verb.clone())),
                ("log", json_arr(log)),
            ])
        })
        .collect();
    vec![
        ("stale", json_bool(stale)),
        (
            "trace",
            json_str(crate::build::trace::hex(trace).into_obj()),
        ),
        ("jobs", json_arr(jobs)),
    ]
}

/// `Lake.sleanDescribe ws dir header?` (slean's lean-patches/0071): the description
/// ([`slean_description`]), when there is one, to `<dir>/workspace.json` (through a `.tmp` and a
/// rename); then up to 600000 polls, a millisecond apart, for `<dir>/verdict`: `native` exits
/// with 254, `probe` answers slean's probe request ([`slean_probes`]: `probe.txt` in,
/// `probes.json` out) and waits for the next verdict, anything else returns.
pub fn slean_describe(
    ws: Obj,
    dir: lean_types::init::system::file_path::FilePath,
    header_q: lean_types::Option<lean_types::lean::setup::ModuleHeader>,
) -> Result<Obj, IoError> {
    let Some(text) = slean_description(&ws, &header_q) else {
        return Ok(Obj::boxed(0));
    };
    let tmp = join(&dir, "workspace.json.tmp");
    lean_calls::init::system::io::write_file(&tmp, &text)?;
    lean_calls::init::system::io::rename(&tmp, &join(&dir, "workspace.json"))?;
    let verdict = join(&dir, "verdict");
    for _ in 0..600000u32 {
        if lean_calls::init::system::io::path_exists(&verdict) {
            match lean_calls::init::system::io::read_file(&verdict)?.as_str() {
                "native" => {
                    lean_calls::init::system::io::exit::<Obj>(254)?;
                }
                // slean asks for probes (spec 031 FR20): `probe.txt` in, `probes.json` out, then
                // the next verdict.
                "probe" => {
                    lean_calls::init::system::io::remove_file(&verdict)?;
                    let req = lean_calls::init::system::io::read_file(&join(&dir, "probe.txt"))?;
                    let answer = slean_probes(&ws, req.as_str());
                    let tmp = join(&dir, "probes.json.tmp");
                    lean_calls::init::system::io::write_file(&tmp, &answer)?;
                    lean_calls::init::system::io::rename(&tmp, &join(&dir, "probes.json"))?;
                    continue;
                }
                _ => {}
            }
            return Ok(Obj::boxed(0));
        }
        lean_calls::init::system::io::sleep(1);
    }
    Ok(Obj::boxed(0))
}

/// `stream.putStr s`, its IO error (if any) as an `Err` of the error object.
fn put_str(stream: lean_types::init::system::io::Stream, s: LString) -> Result<Obj, Obj> {
    let put = Closure::cast_ref(stream.as_obj().ctor().expect("a Stream").field(4));
    lean_obj::closure::decode_est_out(put.apply2(s.into_obj(), Obj::boxed(0)))
}

/// `panic! msg` of `setupFile`'s helpers, at their source position (`mkPanicMessageWithDecl`).
fn setup_file_panic(decl: &str, line: u64, msg: &str) -> lean_obj::Obj {
    lean_calls::init::util::mk_panic_message_with_decl(
        &LString::new("Lake.CLI.Serve"),
        &LString::new(decl),
        lean_obj::Nat::small(line as usize),
        lean_obj::Nat::small(6),
        &LString::new(msg),
    )
    .into_obj()
}

/// `setupFile.print! msg`: `IO.println msg`, `0`; a failure panics and gives `1`.
pub fn setup_file_print(msg: LString) -> u32 {
    let s = format!("{}\n", msg.as_str());
    match put_str(lean_calls::init::system::io::get_stdout(), LString::new(&s)) {
        Ok(_) => 0,
        Err(e) => {
            let e = lean_calls::init::system::io_error::to_string(Value::from_obj(e));
            let msg = setup_file_panic(
                "_private.Lake.CLI.Serve.0.Lake.setupFile.print!",
                126,
                &format!("Failed to print `setup-file` result: {}", e.as_str()),
            );
            use lean_types::BoxedApi as _;
            let default: lean_types::init::prelude::Inhabited<lean_types::Boxed<u32>> =
                Value::from_obj(lean_types::Boxed::new(1u32).into_obj());
            let _ = lean_calls::init::prelude::panic_core(&default, Value::from_obj(msg));
            1
        }
    }
}

/// `setupFile.eprint! msg`: `IO.eprint msg`, a failure caught by a panic.
pub fn setup_file_eprint(msg: LString) {
    if let Err(e) = put_str(lean_calls::init::system::io::get_stderr(), msg.clone()) {
        let e = lean_calls::init::system::io_error::to_string(Value::from_obj(e));
        let text = format!(
            "Failed to print `setup-file` error: {}\nOriginal error:\n{}",
            e.as_str(),
            msg.as_str()
        );
        let msg = setup_file_panic(
            "_private.Lake.CLI.Serve.0.Lake.setupFile.eprint!",
            130,
            &text,
        );
        let default: lean_types::init::prelude::Inhabited<Obj> = Value::from_obj(Obj::boxed(0));
        let _ = lean_calls::init::prelude::panic_core(&default, Value::from_obj(msg));
    }
}

lean_obj::import! {
    fn setup_server_module_c(
        file: Obj,
        path: Obj,
        header: Obj,
        fetch: Obj,
        pkg: &Obj,
        stack: &Obj,
        store: &Obj,
        ctx: &Obj,
        log: Obj,
    ) -> Obj = "l_Lake_setupServerModule";
}

/// `setupServerModule leanFile.toString path header?`, a `FetchM` action: a function of the fetch
/// function, the package, the build stack, the store, the context, the log and the world.
fn setup_server_module_action(file: Obj, path: Obj, header: Obj) -> Closure {
    Closure::from_fn_with(vec![file, path, header], 7, |c, a| {
        setup_server_module_c(
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            a[0].clone(),
            &a[1],
            &a[2],
            &a[3],
            &a[4],
            a[5].clone(),
        )
    })
}

/// Upstream 4-argument `Lake.setupFile` export (without slean's internal `sleanDescribe?` option).
pub fn setup_file_entry(
    load_config: Obj,
    lean_file: lean_types::init::system::file_path::FilePath,
    header_q: lean_types::Option<lean_types::lean::setup::ModuleHeader>,
    build_config: Obj,
) -> u32 {
    setup_file(
        load_config,
        lean_file,
        header_q,
        build_config,
        lean_types::Option::none(),
    )
}

/// `Lake.setupFile loadConfig leanFile header? buildConfig sleanDescribe?`: builds the Lean
/// file's imports and prints its `ModuleSetup` as JSON (the configuration file's own setup when
/// the file is it); exit code 2 (`noConfigFileCode`) without a configuration file, 1 when the
/// workspace's configuration failed earlier (`LAKE_INVALID_CONFIG`), does not load, or the
/// dependencies do not build. With `sleanDescribe?`, the workspace is first offered to slean's
/// native build (`sleanDescribe`).
pub fn setup_file(
    load_config: Obj,
    lean_file: lean_types::init::system::file_path::FilePath,
    header_q: lean_types::Option<lean_types::lean::setup::ModuleHeader>,
    build_config: Obj,
    slean_describe_q: lean_types::Option<lean_types::init::system::file_path::FilePath>,
) -> u32 {
    use lean_types::init::system::file_path::FilePathApi as _;
    let path = crate::util::io::resolve_path(lean_file.clone());
    let config_file = crate::load::package::real_config_file(
        lean_types::init::system::file_path::FilePath::cast_ref(field(&load_config, 8)).clone(),
    );
    if config_file.to_string().as_str().is_empty() {
        return 2;
    }
    if config_file.to_string().as_str() == path.to_string().as_str() {
        // `{ name := configModuleName, plugins := #[loadConfig.lakeEnv.lake.sharedLib] }`: the
        // other fields their defaults (no package, no imports, empty `importArts`/`options`
        // maps, no dynlibs, not a module).
        let lake = field(field(&load_config, 0), 0);
        let shared =
            lean_types::init::system::file_path::FilePath::cast_ref(field(field(lake, 4), 0))
                .clone();
        let plugin = slean_env::setup::plugin_of_file_path(shared).into_obj();
        let setup = Obj::new_ctor(
            0,
            [
                crate::build::consts::cli_load::config_module_name(),
                Obj::boxed(0),
                Obj::boxed(0),
                Obj::boxed(1),
                LArray::<Obj>::new().into_obj(),
                LArray::from_vec(vec![plugin]).into_obj(),
                Obj::boxed(1),
            ],
            1,
        )
        .u8(0, 0)
        .finish();
        let json =
            slean_env::derived::lean_inst_to_json_module_setup_to_json(Value::from_obj(setup));
        return setup_file_print(slean_data::data::json::compress(json));
    }
    if let Some(err_log) =
        lean_calls::init::system::io::get_env(&LString::new(INVALID_CONFIG_ENV_VAR)).get()
    {
        setup_file_eprint(err_log.clone());
        setup_file_eprint(LString::new(
            "Failed to configure the Lake workspace. Please restart the server after fixing the error above.\n",
        ));
        return 1;
    }
    // `loadWorkspace loadConfig |>.toBaseIO buildConfig.toLogConfig`: logged to the configured
    // stream at its level, with ANSI per its mode.
    let log_cfg = field(&build_config, 0).ctor().expect("a LogConfig");
    let (out_lv, ansi_mode) = (log_cfg.u8(1), log_cfg.u8(2));
    let out = crate::util::log::out_stream_get(log_cfg.field(0));
    let use_ansi = crate::util::log::ansi_mode_is_enabled(out.clone(), ansi_mode);
    let logger = Closure::from_fn_with(vec![out.into_obj()], 2, move |c, args| {
        let out = lean_types::init::system::io::Stream::from_obj(c[0].clone());
        crate::util::log::log_to_stream(&args[0], out, out_lv, use_ansi);
        est_out(Ok(Obj::boxed(0)))
    });
    let ws = match load_workspace(load_config, &logger.into_obj()) {
        Ok(ws) => ws,
        Err(_) => {
            setup_file_eprint(LString::new("Failed to load the Lake workspace.\n"));
            return 1;
        }
    };
    if let Some(dir) = slean_describe_q.get() {
        let _ = slean_describe(ws.clone(), dir.clone(), header_q.clone());
    }
    let build = setup_server_module_action(
        lean_file.to_string().clone().into_obj(),
        path.into_obj(),
        header_q.into_obj(),
    );
    match crate::build::run::workspace_run_build(ws, build.into_obj(), build_config) {
        Ok(setup) => {
            let json =
                slean_env::derived::lean_inst_to_json_module_setup_to_json(Value::from_obj(setup));
            setup_file_print(slean_data::data::json::compress(json))
        }
        Err(_) => {
            setup_file_eprint(LString::new("Failed to build module dependencies.\n"));
            1
        }
    }
}
