//! The `slean` command (the slean-cli binary runs [`main`]; spec 004 FR26). Arguments that are not a slean subcommand go to Lean's frontend, so
//! `slean` accepts the same command line as Lean v4.36.0's `lean` (`slean File.lean`,
//! `slean --githash`, the flags Lake passes, ...).
//!
//! Conventions the oracle (slean-oracle) relies on:
//! - A command that cannot handle its input prints `slean: unsupported: <reason>` on stderr
//!   and exits with code 2 (`export` is reserved for the olean track and declines until it
//!   exists).
//! - When `SLEAN_INTERNAL_TRACE` names a file, every invocation appends its arguments to it, so that
//!   the oracle can tell a test that ran slean from one that did not.
//!
//! `slean check FILE.ndjson [-j THREADS] [--stats] [--only NAME]... [--slowest N]` checks a
//! lean4export NDJSON export with slean's kernel, with the Lean Kernel Arena's exit codes:
//! 0 accepted, 1 rejected, 2 declined. `--only` checks just the named declarations (the
//! environment still holds all of them); `--slowest N` prints the N slowest declarations.
//!
//! `slean check --olean --roots=A,B <search dir>...` re-verifies the declarations of .olean files
//! (see `slean_kcheck::olean_check`).

#![forbid(unsafe_code)]

mod daemon;
mod gc;
use slean_reuse::lean as daemon_fast;
mod export;
#[cfg(all(feature = "slean-runtime", target_os = "linux"))]
mod fork_server;
mod repl;
#[cfg(all(target_os = "linux", feature = "slean-runtime"))]
mod worker_zygote;
/// The REPL's input parsing (spec 034 FR1), for slean-fuzz's adversarial suites (spec 003 FR18).
pub use repl::{Input, get_lines_parts, parse};
mod tools;
mod verify_batch;

use slean_term::Terms;
use std::io::Write;
use std::path::PathBuf;
use std::time::Instant;

fn unsupported(reason: &str) -> ! {
    eprintln!("slean: unsupported: {reason}");
    std::process::exit(2);
}

// The coverage hooks Lean's instrumented C calls (`cargo xtask slean --coverage`); linked only
// when named.
#[cfg(feature = "coverage")]
use slean_coverage as _;

/// The toolchain's tools this binary also is (spec 004 FR26): `bin/lake`, `bin/leanc`,
/// `bin/leanexport`, `bin/leanchecker`, `bin/leanir`, `bin/kcheck`, `bin/leantar` and `bin/leanmake`
/// are links to `bin/lean`, and
/// a process started through one runs that tool's `main`, with the compiled code of the packages
/// its own executable did not link hidden ([`hide_packages`]).
const TOOLS: [(&str, fn() -> !, &[&str]); 9] = [
    ("lake", tools::lake::main, &["LeanChecker"]),
    // Lean's `leanmake` script, ported: `make` with the toolchain's `lean.mk` (spec 035 FR4).
    ("leanmake", tools::leanmake::main, LEAN_HIDES),
    ("cadical", tools::cadical::main, LEAN_HIDES),
    ("leanc", slean_leanc::main, LEAN_HIDES),
    (
        "leanexport",
        tools::leanexport::main,
        &["Lake", "LakeMain", "LeanChecker"],
    ),
    ("leanchecker", tools::leanchecker::main, &["LakeMain"]),
    ("leanir", slean_leanir::main, LEAN_HIDES),
    ("kcheck", slean_kcheck::main, LEAN_HIDES),
    ("leantar", tools::leantar::main, LEAN_HIDES),
];

/// The packages `lean` itself hides: the other tools' (its own executable linked none of them).
const LEAN_HIDES: &[&str] = &["Lake", "LakeMain", "LeanExport", "LeanChecker"];

/// Hides the compiled code of `packages` from the interpreter's by-name lookups (spec 004 FR26):
/// their modules' initializers (`initialize_P`, `initialize_P_…`, in every phase) and their
/// declarations (`l_P_…`, `l___private_P_…`). Otherwise their initializers would make the
/// interpreter and `runModInit` run those modules' compiled code here, as Lean does only for code
/// its process links and initializes (spec 015 FR16).
fn hide_packages(packages: &[&str]) {
    let mut exact = Vec::new();
    let mut prefixes = Vec::new();
    for p in packages {
        let (e, pre) = slean_ir::abi::package_symbols(p);
        exact.extend(e);
        prefixes.extend(pre);
    }
    slean_ir::abi::hide_symbols(exact, prefixes);
}

/// Runs the tool this process was started as, if it is not `lean` (spec 004 FR26). Its
/// `IO.appPath` names the tool as its own executable would (slean-rt's, through a symbolic link;
/// a hard link's own path otherwise): Lake hands its own path to the processes it starts as
/// `LAKE`, which must start Lake again. As `lean`, hides the other tools' packages.
fn run_as_tool() {
    if let Some(program) = std::env::args_os().next() {
        let names = TOOLS.map(|(name, _, _)| name);
        if let Some(name) = slean_rt::io::tool_named(&program, &names)
            && let Some((_, main, hides)) = TOOLS.iter().find(|(t, _, _)| *t == name)
        {
            slean_rt::io::set_app_name(std::ffi::OsStr::new(name));
            hide_packages(hides);
            main()
        }
    }
    hide_packages(LEAN_HIDES);
}

/// spec 034 FR12: whether this process was started as `repl` (the toolchain's `bin/repl`, a link to
/// this binary): then it is leanprover-community/repl's executable, `lean repl` with its arguments,
/// for the harnesses that start the REPL by its path (Kimina Lean Server's `lake env <repl>`).
fn started_as_repl(args: &[std::ffi::OsString]) -> bool {
    args.first()
        .is_some_and(|p| slean_rt::io::tool_named(p, &["repl"]).is_some())
}

/// The modules of Lean's implementation and whether a Rust port replaces each (`module\tported`
/// lines), as the binary's link arguments recorded them: [`main`]'s argument.
static PORTED: std::sync::OnceLock<&'static str> = std::sync::OnceLock::new();

/// [`PORTED`], empty before [`main`] sets it.
fn ported_txt() -> &'static str {
    PORTED.get().copied().unwrap_or("")
}

/// spec 035 FR10: what a program linked against slean's `libleanshared` needs of [`main`]'s setup
/// before Lean runs in it (slean's `lean_initialize` calls it through the binary's export
/// `slean_library_setup`): the Lean core in place, the module lookups of a store-held core, the
/// panic hook, and the interpreter for `init!` constants. Once per process.
pub fn library_setup() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        slean_cdn::core::ensure_own();
        slean_env::native_slean::install_store_hook();
        slean_data::util::path::set_store_modules_hook(slean_db::native::store_modules);
        slean_panic::install_hook();
        slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    });
}

/// `--slean-shim-objects DIR PREFIX LIB SEARCH FILE...` (spec 035 FR10): see [`main`].
fn shim_objects(args: &[String]) -> Result<(), String> {
    let [dir, prefix, lib, search, files @ ..] = args else {
        return Err("usage: --slean-shim-objects DIR PREFIX LIB SEARCH FILE...".into());
    };
    let mut undefined = std::collections::BTreeSet::new();
    for f in files {
        undefined.extend(slean_ir::jit::shim::undefined_symbols(
            std::path::Path::new(f),
        )?);
    }
    let undefined: Vec<String> = undefined.into_iter().collect();
    let has = slean_ir::exe_link::library_symbols(std::path::Path::new(lib))?;
    let has = |s: &str| has.contains(s);
    let Some(name) = slean_ir::jit::shim::shim_name(&undefined, &has, prefix) else {
        return Ok(());
    };
    let what = format!("the programs {}", files.join(", "));
    let search = vec![std::path::PathBuf::from(search)];
    let objs = slean_ir::jit::shim::compile_objects(
        &undefined,
        &what,
        &search,
        &has,
        &name,
        std::path::Path::new(dir),
    )?;
    let init = slean_ir::name::module_init_fn_name(&name, None, slean_ir::name::IrPhases::All);
    println!("init {init}");
    for o in objs {
        println!("{}", o.display());
    }
    Ok(())
}

/// The `slean` binary's `main` (the multi-call `lean`, spec 004 FR26): `ported` is the binary's
/// `ported.txt`.
pub fn main(ported: &'static str) {
    let _ = PORTED.set(ported);
    // spec 010 FR38: glibc's heap tuned before anything allocates much
    slean_rt::alloc::tune_system_heap();
    // spec 035 FR8: a release whose Lean core is a store writes it into lib/lean on its first run,
    // before any tool reads it (perf-db; one `stat` once done).
    slean_cdn::core::ensure_own();
    // spec 038 FR1: modules found in a search-path directory's `.store.slean`; FR3: `findAllWithExt`
    // lists them too. Before `run_as_tool`, so that `leanchecker`, `lake` and the other tools find
    // modules held natively as `lean` does.
    slean_env::native_slean::install_store_hook();
    slean_data::util::path::set_store_modules_hook(slean_db::native::store_modules);
    // spec 035 FR10: leanc's links planned for slean's toolchain (a program importing Lean or Lake
    // on slean's `libleanshared`, with its shim), before `run_as_tool` starts `leanc`.
    slean_leanc::set_link_planner(slean_ir::exe_link::plan_leanc);
    run_as_tool();
    slean_panic::install_hook();
    // `init!` steps compute some constants with the interpreter (spec 016 FR22); registered before
    // any of Lean's initializers runs.
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let version = env!("CARGO_PKG_VERSION");
    // lean-patches/0070's command hooks, which Lean's compiled code (later on the link line) calls.
    std::hint::black_box(slean_build::record::entry_points());
    // spec 030 FR2: while recording, a task records into the frame of the query that spawned it.
    if slean_config::log("record").is_some() {
        carry_frames_to_tasks();
    }
    if let Some(trace) = std::env::var_os("SLEAN_INTERNAL_TRACE") {
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(trace)
        {
            let line: Vec<String> = args
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            let _ = writeln!(f, "{}", line.join(" "));
        }
    }
    if started_as_repl(&args) {
        let rest: Vec<String> = args[1..]
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        std::process::exit(repl::main(&rest));
    }
    match args.get(1).and_then(|a| a.to_str()) {
        Some("--slean-version") => {
            println!("slean {version}");
            return;
        }
        // Proof-state snapshots from the command line (spec 032 FR11): a client of this binary's
        // own `--server`.
        Some("snapshot") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(slean_snapshot_client::cli::main(&rest));
        }
        // leanprover-community/repl's protocol (spec 034).
        Some("repl") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(repl::main(&rest));
        }
        // Many independent files checked in one warm process per header (spec 033).
        Some("verify-batch") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(verify_batch::main(&rest));
        }
        Some("--slean-shim-objects") => {
            // spec 035 FR10 (`cargo xtask slean`'s linker wrapper): `--slean-shim-objects DIR PREFIX
            // LIB SEARCH FILE...`, the objects in DIR of the shim of the Lean functions and module
            // initializers the programs FILE import that the shared library LIB lacks, compiled
            // from the IR in SEARCH: `init <symbol>` then one object path per line; nothing when
            // nothing is lacked.
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(match shim_objects(&rest) {
                Ok(()) => 0,
                Err(e) => {
                    eprintln!("slean: {e}");
                    1
                }
            });
        }
        Some("--slean-ported") => {
            // One JSON line per module of Lean's implementation (not `Init`/`Std`): whether a
            // Rust port replaces its compiled code (written by `cargo xtask slean`). A port that
            // still forwards some entry points to the original is not `ported`; its line counts
            // the real Rust entry points and the required ones.
            let status: std::collections::HashMap<&str, (usize, usize)> =
                slean_olean_abi::lean::port_status()
                    .into_iter()
                    .chain(slean_grind::port_status())
                    .map(|(m, real, required)| (m, (real, required)))
                    .collect();
            for line in ported_txt().lines() {
                if let Some((module, ported)) = line.split_once('\t') {
                    match status.get(module) {
                        Some(&(real, required)) => println!(
                            "{{\"module\": \"{module}\", \"ported\": {}, \"real\": {real}, \"required\": {required}}}",
                            ported == "1" && real == required
                        ),
                        None => println!(
                            "{{\"module\": \"{module}\", \"ported\": {}}}",
                            ported == "1"
                        ),
                    }
                }
            }
            return;
        }
        Some("check") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            if rest.iter().any(|a| a == "--olean") {
                std::process::exit(slean_kcheck::olean_check::main(&rest));
            }
            std::process::exit(check(&rest));
        }
        Some("export") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(export::main(&rest));
        }
        Some("build") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(slean_build::cli::main(&rest));
        }
        Some("setup-file") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(slean_build::cli::setup_file(&rest));
        }
        Some("serve") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .filter(|a| a != "--")
                .collect();
            std::process::exit(slean_build::cli::serve(&rest));
        }
        Some("daemon") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(daemon::main(&rest));
        }
        // spec 007 FR9: every cache under its budget now, and what no version reads removed.
        Some("gc") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            std::process::exit(gc::main(&rest));
        }
        _ => {}
    }
    // spec 030 FR29: the fork-server a native `lake build` runs its modules' `lean` in (slean's
    // runtime on Linux only, its children's exits read from a signalfd: elsewhere the build does
    // not start one).
    #[cfg(all(feature = "slean-runtime", target_os = "linux"))]
    if args.get(1).is_some_and(|a| a == fork_server::FLAG) {
        let rest: Vec<String> = args[2..]
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        std::process::exit(fork_server::main(&rest));
    }
    // spec 042 FR1: the language server's worker zygote, and a worker the watchdog started with
    // its socket, which asks it for a forked worker (slean's runtime on Unix only).
    #[cfg(all(target_os = "linux", feature = "slean-runtime"))]
    if args.get(1).is_some_and(|a| a == worker_zygote::FLAG) {
        let rest: Vec<String> = args[2..]
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        std::process::exit(worker_zygote::main(&rest));
    }
    #[cfg(all(target_os = "linux", feature = "slean-runtime"))]
    if args.get(1).is_some_and(|a| a == "--worker") {
        let rest: Vec<String> = args[1..]
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        if let Some(code) = worker_zygote::shim(&rest) {
            std::process::exit(code);
        }
    }
    // spec 038 DEC-3: `--no-proof-cache` turns the proof-term cache off (slean-elab's
    // `proof_cache`, on by default); Lean's own option parsing never sees it.
    let args: Vec<std::ffi::OsString> = if args.iter().skip(1).any(|a| a == "--no-proof-cache") {
        slean_elab::proof_cache::disable();
        let mut it = args.into_iter();
        it.next()
            .into_iter()
            .chain(it.filter(|a| a != "--no-proof-cache"))
            .collect()
    } else {
        args
    };
    // spec 030 FR11: with `SLEAN_DAEMON=1` or `--daemon` first, a check goes to the warm daemon
    // (started on demand); what it does not serve runs cold, without `--daemon`.
    let args = match slean_build::daemon::client::route(&args) {
        slean_build::daemon::client::Route::Done(code) => std::process::exit(code),
        slean_build::daemon::client::Route::Cold(args) => args,
    };
    // Native code of the packages, from `slean build` (unless SLEAN_OFF=aot): decided from the
    // imported modules (spec 015 FR4).
    slean_build::aot::load_from_env();
    // spec 038 FR4: how much of the region cache's mappings the run read (SLEAN_LOG=region-stats),
    // written as the process exits: Lean's shell ends with `IO.Process.exit`.
    if slean_config::log("region-stats").is_some() {
        slean_rt::io::at_exit(write_region_stats);
    }
    slean_olean_abi::externs::set_olean_read_hook(slean_build::aot::note_import);
    match slean_frontend::lean_main_with(&args) {
        Some(code) => {
            // The shell returned without `IO.Process.exit` (a failure before the frontend ran).
            write_region_stats();
            std::process::exit(code)
        }
        None => unsupported(&format!(
            "this build of slean {version} does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_INTERNAL_LINK_ARGS (see crates/slean-frontend/README.md)"
        )),
    }
}

struct CheckArgs {
    file: PathBuf,
    threads: usize,
    stats: bool,
    /// Check only these declarations (by name).
    only: Vec<String>,
    /// Print the times of this many slowest declarations.
    slowest: usize,
    /// The evaluation-based checker (`nbe`) or the reference port (`ref`).
    nbe: bool,
    /// Print the declarations in flight every this many seconds.
    progress: Option<u64>,
    /// Print a digest of the store's expressions after reading the export.
    digest: bool,
}

fn parse_check_args(args: &[String]) -> Result<CheckArgs, String> {
    let mut file = None;
    let mut threads = std::thread::available_parallelism().map_or(4, |n| n.get().min(4));
    let mut stats = false;
    let mut only = Vec::new();
    let mut slowest = 0;
    let mut nbe = true;
    let mut progress = None;
    let mut digest = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-j" | "--threads" => {
                let v = it.next().ok_or("-j needs a value")?;
                threads = v.parse().map_err(|_| format!("bad thread count {v:?}"))?;
            }
            "--stats" => stats = true,
            "--digest" => digest = true,
            "--progress" => {
                let v = it.next().ok_or("--progress needs a number of seconds")?;
                progress = Some(v.parse().map_err(|_| format!("bad seconds {v:?}"))?);
            }
            "--kernel" => match it.next().map(String::as_str) {
                Some("nbe") => nbe = true,
                Some("ref") => nbe = false,
                v => return Err(format!("--kernel takes nbe or ref, not {v:?}")),
            },
            "--only" => only.push(it.next().ok_or("--only needs a declaration name")?.clone()),
            "--slowest" => {
                let v = it.next().ok_or("--slowest needs a count")?;
                slowest = v.parse().map_err(|_| format!("bad count {v:?}"))?;
            }
            s if s.starts_with('-') => return Err(format!("unknown option {s}")),
            s => {
                if file.replace(PathBuf::from(s)).is_some() {
                    return Err("more than one input file".into());
                }
            }
        }
    }
    Ok(CheckArgs {
        file: file.ok_or("missing input file")?,
        threads: threads.max(1),
        stats,
        only,
        slowest,
        nbe,
        progress,
        digest,
    })
}

/// `slean check`; returns the exit code.
fn check(args: &[String]) -> i32 {
    let a = match parse_check_args(args) {
        Ok(a) => a,
        Err(e) => {
            eprintln!(
                "usage: slean check FILE.ndjson [-j THREADS] [--stats] [--only NAME]... [--slowest N]"
            );
            unsupported(&e);
        }
    };
    let t0 = Instant::now();
    // The expression index is built while the kernel starts (see below).
    let read_opts = slean_ndjson::ReadOptions {
        defer_index: true,
        cold_proofs: false,
    };
    let export = match slean_ndjson::read_file_with(&a.file, a.threads, read_opts) {
        Ok(e) => e,
        Err(e) => {
            println!("rejected: malformed export: {e}");
            return 1;
        }
    };
    if a.stats {
        eprintln!(
            "read {} lines, {} declarations, {} expression ids in {:.2?}",
            export.lines,
            export.decls.len(),
            export.store.expr_capacity(),
            t0.elapsed()
        );
    }
    if a.digest {
        eprintln!(
            "store digest {:016x}",
            slean_kcheck::store_digest(&export.store)
        );
    }
    let t1 = Instant::now();
    let mut only = None;
    if !a.only.is_empty() {
        let mut v = Vec::new();
        for n in &a.only {
            match slean_kernel::find_decl(&export.store, &export.decls, n) {
                Some(k) => v.push(k),
                None => unsupported(&format!("no declaration named {n} in the export")),
            }
        }
        only = Some(v);
    }
    let opts = slean_kernel::CheckOptions {
        threads: a.threads,
        only,
        slowest: a.slowest,
        progress: a.progress,
        keep_going: false,
        theorem_values: None,
        renovation: None,
        session_budget: None,
    };
    // Only the reference port looks terms up in the store's expression index: it is built
    // beside the workers, and a lookup before it is done waits for it.
    let report = std::thread::scope(|s| {
        s.spawn(|| export.store.build_deferred_index());
        if a.nbe {
            slean_kernel::nbe::check_export_nbe(&export.store, &export.decls, &opts)
        } else {
            slean_kernel::check_export_with(&export.store, &export.decls, &opts)
        }
    });
    let result = report.result;
    if a.stats {
        eprintln!("checked in {:.2?}", t1.elapsed());
    }
    if !report.slowest.is_empty() {
        eprintln!("slowest declarations:");
        for (secs, k) in &report.slowest {
            let name = match &export.decls[*k] {
                slean_ndjson::ExportDecl::Constant(c) => export.store.name_to_string(c.name()),
                slean_ndjson::ExportDecl::Inductive { types, .. } => types
                    .first()
                    .map_or_else(String::new, |t| export.store.name_to_string(t.cval.name)),
            };
            eprintln!("  {secs:9.3} s  #{k} {name}");
        }
    }
    match result {
        Ok(()) => {
            println!("accepted {} declarations", export.decls.len());
            0
        }
        Err(e) => match e.error.failure {
            slean_kernel::Failure::Reject => {
                println!("rejected: declaration #{} {e}", e.decl);
                1
            }
            slean_kernel::Failure::Decline => {
                println!("declined: declaration #{} {e}", e.decl);
                eprintln!("slean: unsupported: {}", e.error.msg);
                2
            }
        },
    }
}

/// Makes recording frames follow tasks (slean-record's hooks on slean-rt's task manager); with
/// Lean's C++ runtime linked, tasks do not carry frames.
pub fn carry_frames_to_tasks() -> bool {
    #[cfg(feature = "slean-runtime")]
    {
        let (capture, enter, exit, release) = slean_build::record::task_context_hooks();
        slean_rt::task_context::set_task_context_hooks(slean_rt::task_context::TaskContextHooks {
            capture,
            enter,
            exit,
            release,
        });
        true
    }
    #[cfg(not(feature = "slean-runtime"))]
    false
}

#[cfg(test)]
mod repl_name_tests {
    /// spec 034 FR12: a process started through a `repl` link (any directory) is the REPL; through
    /// `lean` or another tool's link it is not.
    #[test]
    fn a_repl_link_runs_the_repl() {
        let args = |p: &str| vec![std::ffi::OsString::from(p), "x".into()];
        assert!(super::started_as_repl(&args("repl")));
        assert!(super::started_as_repl(&args("/opt/slean/bin/repl")));
        assert!(!super::started_as_repl(&args("/opt/slean/bin/lean")));
        assert!(!super::started_as_repl(&args("lake")));
        assert!(!super::started_as_repl(&args("repl-old")));
        assert!(!super::started_as_repl(&[]));
    }
}

/// spec 038 FR4 (`SLEAN_LOG=region-stats`), as the process exits: the region cache's mappings
/// (`regions <mapped> <resident>`, where `/proc` is) and the regions read
/// (`region-reads <read> <relocated> <walked>`: those away from their base address, whose every
/// pointer the reader fixed, and those walked to validate them), on every system.
fn write_region_stats() {
    slean_db::native::write_region_stats();
    let (read, relocated, walked) = slean_olean_abi::reader::read_counts();
    slean_config::logln!("region-stats", "region-reads {read} {relocated} {walked}");
}
