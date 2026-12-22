//! Port of Lake's `Lake.CLI.Serve` (`src/lake/Lake/CLI/Serve.lean`): `lake serve`, the Lean
//! language server started with the loaded workspace's environment (or plain `lean --server`
//! when the configuration has errors), and `setup-file`, which builds a file's imports for the
//! server. Lake code is not under a heartbeat budget.
//!
//! Layouts: `Lake.Env` holds `lean` (`LeanInstall`) at 1, whose `lean` (the `lean` binary) is
//! field 7; a `Workspace` holds its packages at 4 (the root first); `OutStream.stderr` is the
//! scalar 1; `LogLevel.info` is 1 and `AnsiMode.auto` 0; a `Log` is its entries array (a
//! single-field structure).

#![forbid(unsafe_code)]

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
#[lean_obj::lean_export("Lake.invalidConfigEnvVar", module = "Lake.CLI.Serve")]
pub fn invalid_config_env_var() -> LString {
    LString::new(INVALID_CONFIG_ENV_VAR)
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

/// `Lake.serve config args`: the server's exit code.
#[lean_obj::lean_export("Lake.serve", io, boxed)]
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
            slean_init::system::init::system::io::eprintln_aux(LString::new(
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

/// `stream.putStr s`, its IO error (if any) as an `Err` of the error object.
fn put_str(stream: lean_types::init::system::io::Stream, s: LString) -> Result<Obj, Obj> {
    let put = Closure::cast_ref(stream.as_obj().ctor().expect("a Stream").field(4));
    lean_obj::closure::decode_est_out(put.apply2(s.into_obj(), Obj::boxed(0)))
}

/// `panic! msg` of `setupFile`'s helpers, at their source position (`mkPanicMessageWithDecl`).
fn setup_file_panic(decl: &str, line: u64, msg: &str) -> lean_obj::Obj {
    slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lake.CLI.Serve"),
        &LString::new(decl),
        lean_obj::Nat::small(line as usize),
        lean_obj::Nat::small(6),
        &LString::new(msg),
    )
    .into_obj()
}

/// `setupFile.print! msg`: `IO.println msg`, `0`; a failure panics and gives `1`.
#[lean_obj::lean_export("_private.Lake.CLI.Serve.0.Lake.setupFile.print!", world, boxed)]
pub fn setup_file_print(msg: LString) -> u32 {
    let s = format!("{}\n", msg.as_str());
    match put_str(
        lean_types::externs::init::system::io::get_stdout(),
        LString::new(&s),
    ) {
        Ok(_) => 0,
        Err(e) => {
            let e = slean_init::system::init::system::io_error::to_string(Value::from_obj(e));
            let msg = setup_file_panic(
                "_private.Lake.CLI.Serve.0.Lake.setupFile.print!",
                126,
                &format!("Failed to print `setup-file` result: {}", e.as_str()),
            );
            use lean_types::BoxedApi as _;
            let default: lean_types::init::prelude::Inhabited<lean_types::Boxed<u32>> =
                Value::from_obj(lean_types::Boxed::new(1u32).into_obj());
            let _ = lean_types::externs::init::prelude::panic_core(&default, Value::from_obj(msg));
            1
        }
    }
}

/// `setupFile.eprint! msg`: `IO.eprint msg`, a failure caught by a panic.
#[lean_obj::lean_export("_private.Lake.CLI.Serve.0.Lake.setupFile.eprint!", world, boxed)]
pub fn setup_file_eprint(msg: LString) {
    if let Err(e) = put_str(
        lean_types::externs::init::system::io::get_stderr(),
        msg.clone(),
    ) {
        let e = slean_init::system::init::system::io_error::to_string(Value::from_obj(e));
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
        let _ = lean_types::externs::init::prelude::panic_core(&default, Value::from_obj(msg));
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
    Closure::from_fn_with(vec![file, path, header], 7, |c, mut a| {
        let (fetch, log) = (a[0].take(), a[5].take());
        setup_server_module_c(
            c[0].take(),
            c[1].take(),
            c[2].take(),
            fetch,
            &a[1],
            &a[2],
            &a[3],
            &a[4],
            log,
        )
    })
}

/// `Lake.setupFile loadConfig leanFile header? buildConfig`: builds the Lean
/// file's imports and prints its `ModuleSetup` as JSON (the configuration file's own setup when
/// the file is it); exit code 2 (`noConfigFileCode`) without a configuration file, 1 when the
/// workspace's configuration failed earlier (`LAKE_INVALID_CONFIG`), does not load, or the
/// dependencies do not build.
#[lean_obj::lean_export("Lake.setupFile", world, boxed)]
pub fn setup_file_entry(
    load_config: Obj,
    lean_file: lean_types::init::system::file_path::FilePath,
    header_q: lean_types::Option<lean_types::lean::setup::ModuleHeader>,
    build_config: Obj,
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
        let plugin = slean_lean::env::setup::plugin_of_file_path(shared).into_obj();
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
        let json = ::lean_types::lean::setup::lean_inst_to_json_module_setup_to_json::<
            ::slean_lean::data::derive_rt::Rt,
        >(Value::from_obj(setup));
        return setup_file_print(slean_lean::data::data::json::compress(json));
    }
    if let Some(err_log) =
        lean_types::externs::init::system::io::get_env(&LString::new(INVALID_CONFIG_ENV_VAR)).get()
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
        let out = lean_types::init::system::io::Stream::from_obj(c[0].take());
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
    let build = setup_server_module_action(
        lean_file.to_string().clone().into_obj(),
        path.into_obj(),
        header_q.into_obj(),
    );
    match crate::build::run::workspace_run_build(ws, build.into_obj(), build_config) {
        Ok(setup) => {
            let json = ::lean_types::lean::setup::lean_inst_to_json_module_setup_to_json::<
                ::slean_lean::data::derive_rt::Rt,
            >(Value::from_obj(setup));
            // spec 015 FR78: for the language server's worker (slean's `lean` alone reads it).
            use lean_types::lean::data::json::basic::{Json, JsonApi as _};
            let name = lean_file.to_string();
            let natives =
                match crate::build::native_precompile::checked_native_imports(name.as_str()) {
                    Ok(natives) => natives,
                    Err(e) => {
                        setup_file_eprint(LString::new(&format!("error: {e}\n")));
                        return 1;
                    }
                };
            let json = match natives.is_empty() {
                true => json,
                false => {
                    let names = natives.iter().map(|m| Json::str(LString::new(m))).collect();
                    slean_lean::data::data::json::set_obj_val_bang(
                        json,
                        LString::new(
                            slean_lean::server::server::file_worker::setup_file::NATIVE_IMPORTS,
                        ),
                        Json::arr(LArray::from_vec(names)),
                    )
                }
            };
            setup_file_print(slean_lean::data::data::json::compress(json))
        }
        Err(_) => {
            setup_file_eprint(LString::new("Failed to build module dependencies.\n"));
            1
        }
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `Lake.noConfigFileCode`
    #[lean_obj::lean_export("Lake.noConfigFileCode", module = "Lake.CLI.Serve")]
    pub fn c_l_lake_noconfigfilecode() -> u32 {
        2u32
    }
}
