//! Port of Lake's `Lake.CLI.Serve` (`src/lake/Lake/CLI/Serve.lean`): `lake serve`, the Lean
//! language server started with the loaded workspace's environment (or plain `lean --server`
//! when the configuration has errors). `setupFile` stays the original's. Lake code is not under
//! a heartbeat budget.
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
