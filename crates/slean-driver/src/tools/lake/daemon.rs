//! `lake`'s warm daemon (spec 030 FR19): `lake --slean-daemon --socket <path> [--idle <seconds>]
//! [--detach]` initializes Lake's modules once, then serves the `lake build` command lines that
//! `SLEAN_DAEMON` routes to it ([`slean_build::daemon::client::route_lake`]) with slean-build's
//! daemon server (relayed output, exit codes, idle exit, `--status` and `--stop`).
//!
//! Per request, Lake's own loader loads the workspace in-process, its log kept
//! ([`slean_lake::cli::main::load_for_daemon`]). When slean-build plans the build from the
//! workspace's description (lean-patches/0071's, without its files), the log is printed and the
//! build runs natively; otherwise Lake's own `build` goes on with the loaded workspace, as the
//! child of `--slean-describe` does, so a workspace is never loaded twice.

use lean_obj::Obj;
use serde_json::{Value, json};
use slean_build::daemon::server::{CheckRequest, CheckResult, Engine, ServeConfig};
use slean_lake::cli::main::DaemonOutcome;
use std::path::PathBuf;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

/// The option that starts the daemon, first on `lake`'s command line.
pub const OPTION: &str = "--slean-daemon";

static CONFIG: OnceLock<ServeConfig> = OnceLock::new();

const USAGE: &str = "usage: lake --slean-daemon --socket <path> [--idle <seconds>] [--detach]";

/// `lake --slean-daemon <args>` (the arguments after the option): the daemon's exit code.
pub fn serve(args: &[String]) -> i32 {
    let mut socket = None;
    let mut idle = ServeConfig::idle_from_env();
    let mut detach = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--socket" => match it.next() {
                Some(s) => socket = Some(PathBuf::from(s)),
                None => return usage("--socket needs a path"),
            },
            "--idle" => match it.next().and_then(|s| s.parse::<u64>().ok()) {
                Some(s) => idle = Duration::from_secs(s.max(1)),
                None => return usage("--idle needs a number of seconds"),
            },
            "--detach" => detach = true,
            s => return usage(&format!("unknown argument {s}")),
        }
    }
    let Some(socket) = socket else {
        return usage("--socket is required");
    };
    let _ = CONFIG.set(ServeConfig {
        socket,
        idle,
        detach,
    });
    super::run_with(serve_main)
}

fn usage(msg: &str) -> i32 {
    eprintln!("lake --slean-daemon: {msg}\n{USAGE}");
    2
}

/// The daemon's `main`, Lake's modules initialized.
fn serve_main(_args: Obj) -> Result<Obj, Obj> {
    let cfg = CONFIG.get().expect("set before Lean starts");
    let mut engine = LakeEngine::default();
    let code = slean_build::daemon::server::serve(cfg, &mut engine);
    Ok(Obj::boxed(code as usize))
}

/// Requests served, by how they ended.
#[derive(Default)]
struct LakeEngine {
    /// Built natively from the description.
    native: u64,
    /// Built by Lake's own `build`.
    lake: u64,
    /// Ended before or while loading (option errors, failed loads).
    exited: u64,
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

fn exit(code: i32, stats: Value) -> CheckResult {
    CheckResult::Exit {
        code,
        stats,
        // The daemon keeps nothing a project file could make stale: every request loads anew.
        read: Vec::new(),
    }
}

impl Engine for LakeEngine {
    fn parses_args(&self) -> bool {
        false
    }

    /// spec 030 FR17: every thread that took part gives back what other threads freed into its
    /// heap (a block another thread frees waits for its page's owner to collect it): the build
    /// workers (rayon's pool, slean-build's `dag::run`), this thread and the task manager's workers
    /// (`task::collect_all`: they ran the in-process probe's Lake jobs, and back-to-back requests
    /// never leave them idle long enough to collect by themselves). Without it, a worker kept the
    /// memory of the heaviest request it ever ran, and the daemon grew with every request on a
    /// many-core machine.
    fn after_reply(&mut self) {
        rayon::broadcast(|_| slean_rt::alloc::collect());
        slean_rt::task::collect_all();
    }

    fn check(&mut self, req: &CheckRequest) -> CheckResult {
        let args = req.raw;
        // The client checked these too; the workspace may have changed since.
        if let Err(why) = slean_build::lake::native::daemon_routable(args) {
            return CheckResult::Unsupported(why);
        }
        let t = Instant::now();
        let load = match slean_lake::cli::main::load_for_daemon(args) {
            Err(why) => return CheckResult::Unsupported(why),
            Ok(DaemonOutcome::Exited(code)) => {
                self.exited += 1;
                return exit(code as i32, json!({"path": "load", "load_ms": ms(t)}));
            }
            Ok(DaemonOutcome::Loaded(load)) => load,
        };
        let load_ms = ms(t);
        let t = Instant::now();
        let planned = load
            .description()
            .ok_or_else(|| "a target lakefile.toml cannot express".to_string())
            .and_then(|d| {
                slean_build::lake::native::plan_described(args, &d, &mut |libs| load.probe(libs))
            });
        let plan_ms = ms(t);
        let t = Instant::now();
        match planned {
            Ok(planned) => {
                load.replay();
                let code = slean_build::lake::native::run_planned(&planned, args);
                self.native += 1;
                exit(
                    code,
                    json!({"path": "native", "load_ms": load_ms, "plan_ms": plan_ms, "build_ms": ms(t)}),
                )
            }
            // Lake's own build ends a `--no-build` that needs building with `IO.Process.exit 3`
            // (`finalizeBuild`), which would end the daemon: such a request runs cold (nothing has
            // been printed yet).
            Err(why) if args.iter().any(|a| a == "--no-build") => {
                CheckResult::Unsupported(format!("--no-build through Lake's own build ({why})"))
            }
            Err(why) => {
                let code = load.lake_runs();
                self.lake += 1;
                exit(
                    code as i32,
                    json!({"path": "lake", "why": why, "load_ms": load_ms, "build_ms": ms(t)}),
                )
            }
        }
    }

    fn flush_output(&mut self) {
        slean_lake::cli::main::flush_lean_output();
    }

    fn status(&self) -> Value {
        json!({"tool": "lake", "native": self.native, "lake": self.lake, "exited": self.exited})
    }
}
