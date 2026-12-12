//! The `slean` command. Arguments that are not a slean subcommand go to Lean's frontend, so
//! `slean` accepts the same command line as Lean v4.36.0's `lean` (`slean File.lean`,
//! `slean --githash`, the flags Lake passes, ...).
//!
//! Conventions the oracle (slean-oracle) relies on:
//! - A command that cannot handle its input prints `slean: unsupported: <reason>` on stderr
//!   and exits with code 2 (`export` is reserved for the olean track and declines until it
//!   exists).
//! - When `SLEAN_TRACE` names a file, every invocation appends its arguments to it, so that
//!   the oracle can tell a test that ran slean from one that did not.
//! - With `SLEAN_RUST_CHECK` and `SLEAN_RUST_CHECK_LOG` set, every process first appends
//!   `{"check": <spec>, "ported": [<modules>], "pid": <pid>, "args": [<argv>]}` to the log (each
//!   mismatch line carries the same `pid`, so it can be traced to its item), and with
//!   `SLEAN_CROSSCHECK` and `SLEAN_CROSSCHECK_LOG` set, `{"crosscheck": <value>}`, so that a run
//!   with no mismatch can be told from a run that checked nothing.
//!
//! `slean check FILE.ndjson [-j THREADS] [--stats] [--only NAME]... [--slowest N]` checks a
//! lean4export NDJSON export with slean's kernel, with the Lean Kernel Arena's exit codes:
//! 0 accepted, 1 rejected, 2 declined. `--only` checks just the named declarations (the
//! environment still holds all of them); `--slowest N` prints the N slowest declarations.
//!
//! `slean check --olean --roots=A,B <search dir>...` re-verifies the declarations of .olean files
//! (see `slean_kcheck::olean_check`).

mod daemon;
mod daemon_fast;
mod export;
mod repl;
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

fn main() {
    slean_panic::install_hook();
    // `init!` steps compute some constants with the interpreter (spec 016 FR22); registered before
    // any of Lean's initializers runs.
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let version = env!("CARGO_PKG_VERSION");
    // lean-patches/0070's command hooks, which Lean's compiled code (later on the link line) calls.
    std::hint::black_box(slean_build::record::entry_points());
    // spec 030 FR2: while recording, a task records into the frame of the query that spawned it.
    if std::env::var_os("SLEAN_RECORD_LOG").is_some() {
        carry_frames_to_tasks();
    }
    announce_checks();
    if let Some(trace) = std::env::var_os("SLEAN_TRACE") {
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
            for line in include_str!(concat!(env!("OUT_DIR"), "/ported.txt")).lines() {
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
        _ => {}
    }
    // spec 030 FR11: with `SLEAN_DAEMON=1` or `--daemon` first, a check goes to the warm daemon
    // (started on demand); what it does not serve runs cold, without `--daemon`.
    let args = match slean_build::daemon::client::route(&args) {
        slean_build::daemon::client::Route::Done(code) => std::process::exit(code),
        slean_build::daemon::client::Route::Cold(args) => args,
    };
    // Native code of the packages, from `slean build` (unless SLEAN_AOT=0): decided from the
    // imported modules (spec 015 FR4).
    slean_build::aot::load_from_env();
    slean_olean_abi::externs::set_olean_read_hook(slean_build::aot::note_import);
    match slean_frontend::lean_main_with(&args) {
        Some(code) => std::process::exit(code),
        None => unsupported(&format!(
            "this build of slean {version} does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md)"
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
    let read_opts = slean_export::ReadOptions { defer_index: true };
    let export = match slean_export::read_file_with(&a.file, a.threads, read_opts) {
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
                slean_export::ExportDecl::Constant(c) => export.store.name_to_string(c.name()),
                slean_export::ExportDecl::Inductive { types, .. } => types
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

/// The modules whose Rust ports replace Lean's compiled code in this binary.
fn ported_modules() -> Vec<&'static str> {
    include_str!(concat!(env!("OUT_DIR"), "/ported.txt"))
        .lines()
        .filter_map(|l| l.strip_suffix("\t1"))
        .collect()
}

/// Announces active checks in their logs (see the crate documentation).
fn announce_checks() {
    let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    let append = |path: std::ffi::OsString, line: String| {
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
        {
            let _ = f.write_all(line.as_bytes());
        }
    };
    if let (Ok(spec), Some(log)) = (
        std::env::var("SLEAN_RUST_CHECK"),
        std::env::var_os("SLEAN_RUST_CHECK_LOG"),
    ) {
        let ported: Vec<String> = ported_modules()
            .iter()
            .map(|m| format!("\"{}\"", esc(m)))
            .collect();
        append(
            log,
            format!(
                "{{\"check\": \"{}\", \"ported\": [{}], \"pid\": {}, \"args\": [{}]}}\n",
                esc(&spec),
                ported.join(", "),
                std::process::id(),
                std::env::args()
                    .map(|a| format!("\"{}\"", esc(&a)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        );
    }
    if let (Ok(v), Some(log)) = (
        std::env::var("SLEAN_CROSSCHECK"),
        std::env::var_os("SLEAN_CROSSCHECK_LOG"),
    ) {
        append(log, format!("{{\"crosscheck\": \"{}\"}}\n", esc(&v)));
    }
}

/// Rust allocations go to the linked Lean runtime's allocator (mimalloc in Lean's runtime, the
/// runtime's heap in slean-rt), which is several times faster than glibc's for the small
/// allocations of slean's Rust code (import maps, the IR interpreter's interning).
#[cfg(feature = "slean-runtime")]
#[global_allocator]
static GLOBAL: slean_rt::alloc::RustAlloc = slean_rt::alloc::RustAlloc;

/// Without a Lean runtime linked (the build `cargo xtask kbench-build` benchmarks), the
/// system allocator with transparent huge pages asked for on large blocks: checking a large
/// export reads gigabytes at random, and with 4 KB pages most reads also miss the TLB.
#[cfg(all(not(slean_linked), not(feature = "slean-runtime")))]
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;

#[cfg(all(slean_linked, not(feature = "slean-runtime")))]
mod lean_alloc {
    use std::alloc::{GlobalAlloc, Layout};
    unsafe extern "C" {
        fn mi_malloc(size: usize) -> *mut u8;
        fn mi_malloc_aligned(size: usize, align: usize) -> *mut u8;
        fn mi_zalloc_aligned(size: usize, align: usize) -> *mut u8;
        fn mi_realloc_aligned(p: *mut u8, size: usize, align: usize) -> *mut u8;
        fn mi_free(p: *mut u8);
    }
    pub struct LeanAlloc;
    // SAFETY: mimalloc's functions honor `GlobalAlloc`'s contract: blocks of at least the asked
    // size at the asked alignment (the aligned variants above 8 bytes, which `mi_malloc`
    // guarantees), null on failure, freed only by `mi_free` (any block, whatever its layout).
    unsafe impl GlobalAlloc for LeanAlloc {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            // SAFETY: see the impl.
            unsafe {
                if l.align() <= 8 {
                    mi_malloc(l.size())
                } else {
                    mi_malloc_aligned(l.size(), l.align())
                }
            }
        }
        unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
            // SAFETY: see the impl (zeroed by mimalloc).
            unsafe { mi_zalloc_aligned(l.size(), l.align()) }
        }
        unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
            // SAFETY: `p` is a live block of this allocator at alignment `l.align()` (the
            // caller's contract), kept at that alignment.
            unsafe { mi_realloc_aligned(p, new_size, l.align()) }
        }
        unsafe fn dealloc(&self, p: *mut u8, _l: Layout) {
            // SAFETY: `p` is a live block of this allocator (the caller's contract).
            unsafe { mi_free(p) }
        }
    }
    #[global_allocator]
    static GLOBAL: LeanAlloc = LeanAlloc;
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
