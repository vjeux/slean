//! The `slean` command (the slean-cli binary runs [`main`]; spec 004 FR26). Arguments that are not a slean subcommand go to Lean's frontend, so
//! `slean` accepts the same command line as Lean v4.37.0's `lean` (`slean File.lean`,
//! `slean --githash`, the flags Lake passes, ...).
//!
//! Conventions the oracle (slean-oracle) relies on:
//! - A command that cannot handle its input prints `slean: unsupported: <reason>` on stderr
//!   and exits with code 2 (`export` is reserved for the olean track and declines until it
//!   exists).
//! - When `SLEAN_INTERNAL_TRACE` names a file, every invocation appends its arguments to it, so that
//!   the oracle can tell a test that ran slean from one that did not.
//!
//! An export is checked by Lean's own command for it, `leanchecker --from-export FILE.ndjson`
//! (slean-frontend's leanchecker, on slean-kernel), and an `.olean` closure by `leanchecker
//! --fresh`.

#![forbid(unsafe_code)]

/// spec 028 FR5, spec 004 FR37: `bv_decide`'s in-process CaDiCaL search, registered into
/// slean-lean's port at startup.
mod cadical_search;
#[cfg(feature = "slean-runtime")]
mod deferred_init;
mod gc;
#[cfg(feature = "slean-runtime")]
mod lake_worker;
mod repl;
#[cfg(feature = "slean-runtime")]
mod sessions;
#[cfg(feature = "slean-runtime")]
mod worker_decline;
/// The REPL's input parsing (spec 034 FR1), for slean-fuzz's adversarial suites (spec 003 FR18).
pub use repl::{Input, get_lines_parts, parse};
mod check;
mod check_queue;
mod expected;
mod tools;

use slean_base::toolchain::Toolchain;
use std::io::Write;

fn unsupported(reason: &str) -> i32 {
    eprintln!("slean: unsupported: {reason}");
    2
}

/// The toolchain's tools this binary also is (spec 004 FR26): `bin/lake`, `bin/leanc`,
/// `bin/leanexport`, `bin/leanchecker`, `bin/leanir`, `bin/leantar` and `bin/leanmake` are links
/// to `bin/lean`, and
/// a process started through one runs that tool's `main`, with the compiled code of the packages
/// its own executable did not link hidden ([`hide_packages`]).
const TOOLS: [(&str, fn() -> i32, &[&str]); 8] = [
    ("lake", tools::lake::main, &["LeanChecker"]),
    // Lean's `leanmake` script, ported: `make` with the toolchain's `lean.mk` (spec 035 FR4).
    ("leanmake", tools::leanmake::main, LEAN_HIDES),
    ("cadical", tools::cadical::main, LEAN_HIDES),
    ("leanc", slean_ir::leanc::main, LEAN_HIDES),
    (
        "leanexport",
        tools::leanexport::main,
        &["Lake", "LakeMain", "LeanChecker"],
    ),
    // (Lake's too, whose modules it initializes: [`tools::leanchecker`])
    (
        "leanchecker",
        tools::leanchecker::main,
        &["Lake", "LakeMain"],
    ),
    ("leanir", slean_frontend::leanir::main, LEAN_HIDES),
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
    let (exact, prefixes) = symbols_of(packages);
    slean_ir::abi::hide_symbols(exact, prefixes);
}

/// The names of the compiled code of `packages`, whole and as prefixes ([`slean_ir::abi::package_symbols`]).
fn symbols_of(packages: &[&str]) -> (Vec<String>, Vec<String>) {
    let each = packages.iter().map(|p| slean_ir::abi::package_symbols(p));
    let (exact, prefixes): (Vec<_>, Vec<_>) = each.unzip();
    (exact.concat(), prefixes.concat())
}

/// Runs the tool this process was started as, if it is not `lean` (spec 004 FR26). Its
/// `IO.appPath` names the tool as its own executable would (slean-rt's, through a symbolic link;
/// a hard link's own path otherwise): Lake hands its own path to the processes it starts as
/// `LAKE`, which must start Lake again. As `lean`, hides the other tools' packages.
fn run_as_tool() -> Option<i32> {
    if let Some(program) = std::env::args_os().next() {
        let names = TOOLS.map(|(name, _, _)| name);
        if let Some(name) = slean_rt::io::tool_named(&program, &names)
            && let Some((_, main, hides)) = TOOLS.iter().find(|(t, _, _)| *t == name)
        {
            slean_rt::io::set_app_name(std::ffi::OsStr::new(name));
            hide_packages(hides);
            return Some(main());
        }
    }
    hide_packages(LEAN_HIDES);
    None
}

/// spec 034 FR12: whether this process was started as `repl` (the toolchain's `bin/repl`, a link to
/// this binary): then it is leanprover-community/repl's executable, `lean repl` with its arguments,
/// for the harnesses that start the REPL by its path (Kimina Lean Server's `lake env <repl>`).
fn started_as_repl(args: &[std::ffi::OsString]) -> bool {
    args.first()
        .is_some_and(|p| slean_rt::io::tool_named(p, &["repl"]).is_some())
}

/// spec 004 FR26: the first argument of a process that slean starts for one of its own commands (`repl`'s and `check`'s workers), before the
/// command, which no file's name is taken for then ([`names_a_file`]).
pub(crate) const COMMAND: &str = "--slean-command";

/// spec 004 FR26: whether `word`, the first argument of `program`, is a file's name and not one of slean's commands: with a file called `repl` in the
/// current directory, `lean repl` compiles it, as official Lean does. (There's no `slean` of official Lean's: its first word is a command always.)
fn names_a_file(program: &std::ffi::OsStr, word: &str) -> bool {
    slean_rt::io::tool_named(program, &["slean"]).is_none()
        && !word.starts_with('-')
        && std::path::Path::new(word).is_file()
}

/// spec 035 FR10: what a program linked against slean's `libleanshared` needs of [`main`]'s setup
/// before Lean runs in it (the runtime's initializer calls it, `slean_library_setup`): the module lookups of a natively held core, the
/// panic hook, and what every process that runs Lean code sets up (FR33). Once per process, and not in slean's own binary, which has this
/// too: [`main`] did it all.
pub fn library_setup() {
    if !SLEAN_BINARY.load(std::sync::atomic::Ordering::SeqCst) {
        set_up_a_program(|| {
            // (spec 017 FR83: what an import leaves for later is made where the program reads it)
            slean_os::late::look_around_in_a_users_program();
            slean_frontend::set_up()
        });
    }
}

/// spec 035 FR51: [`library_setup`] of a program that slean's library is linked into: nothing is referred to that it doesn't use.
pub fn program_setup() {
    set_up_a_program(slean_frontend::install);
}

fn set_up_a_program(frontend: fn()) {
    static ONCE: slean_base::sync::Once = slean_base::sync::Once::new();
    ONCE.call_once(|| {
        slean_lean::env::native_slean::install_pack_hooks();
        slean_base::panic::install_hook();
        slean_lean::compiler_ir::compiler::name_demangling::install_backtrace_demangler();
        frontend();
        slean_base::natives::note_initializers();
        // The program's own code.
        slean_base::natives::note_foreign_code();
    });
}

/// Writes what a command of xtask's has `said`, or why it couldn't. Its exit code.
fn said(said: Result<String, String>) -> i32 {
    match said {
        Ok(all) => i32::from(std::io::stdout().write_all(all.as_bytes()).is_err()),
        Err(e) => {
            eprintln!("slean: {e}");
            1
        }
    }
}

/// `--slean-library-objects DIR THERE SEARCH` (spec 035 FR50): see [`main`].
fn library_objects(args: &[String]) -> Result<(), String> {
    let [dir, there, search] = args else {
        return Err("usage: --slean-library-objects DIR THERE SEARCH".into());
    };
    let there = std::fs::read_to_string(there).map_err(|e| format!("{there}: {e}"))?;
    let there = there.lines().map(str::to_string).collect();
    let search = [std::path::PathBuf::from(search)];
    let dir = std::path::Path::new(dir);
    let mut objects = slean_ir::jit::rest::objects(&there, &search, dir)?;
    objects.extend(slean_ir::jit::rest::constants(&there, &search, dir)?);
    for object in objects {
        println!("{}", object.display());
    }
    Ok(())
}

/// Whether this process is slean's own binary ([`main`]), not a program linked against its
/// `libleanshared` (spec 035 FR10), whose generated `main` runs [`library_setup`] first.
static SLEAN_BINARY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The oracle's record of what ran (spec 040 FR3): with `SLEAN_INTERNAL_TRACE` naming a file, every
/// invocation appends its arguments to it, whichever tool it is started as, before that tool runs.
fn record_invocation() {
    let Some(trace) = slean_base::env::SLEAN_INTERNAL_TRACE.get() else {
        return;
    };
    let file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(trace);
    if let Ok(mut f) = file {
        let line: Vec<String> = std::env::args_os()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let _ = writeln!(f, "{}", line.join(" "));
    }
}

/// The `slean` binary's `main` (the multi-call `lean`, spec 004 FR26): the only place where a command's process ends
/// (spec 010 FR79).
pub fn main() {
    slean_rt::ending::process_exit(run())
}

/// [`main`]'s exit code.
fn run() -> i32 {
    SLEAN_BINARY.store(true, std::sync::atomic::Ordering::SeqCst);
    // spec 044 FR49: the idle process whose id is a module's
    if std::env::args_os()
        .nth(1)
        .is_some_and(|a| a == slean_rt::own_pid::IDLE_FLAG)
    {
        let _ = std::io::copy(&mut std::io::stdin(), &mut std::io::sink());
        return 0;
    }
    slean_rt::init::prepare_console();
    // spec 036 FR3: children's exit statuses readable even where `SIGCHLD` came ignored (`lake`'s own, too)
    #[cfg(unix)]
    slean_rt::process::sigchld_not_ignored();
    // spec 044 FR41: where the build that started this process has its runs noted
    slean_rt::runs::read_environment();
    // spec 042 FR6: the language server (`lean --server`, the watchdog) and every process it
    // starts (its workers: the flag is inherited) map no transparent huge page.
    #[cfg(target_os = "linux")]
    if std::env::args_os().nth(1).is_some_and(|a| a == "--server") {
        let _ = nix::sys::prctl::set_thp_disable(true);
    }
    // spec 010 FR49: the descriptor table sized while the process has one thread (a table its
    // threads share grows only after an RCU grace period, seconds on a loaded machine)
    slean_rt::init::reserve_fd_table(slean_rt::init::RESERVED_FDS);
    // spec 010 FR38: glibc's heap tuned before anything allocates much; spec 042 FR8: the
    // language server's file workers map their large blocks apart.
    let worker = std::env::args_os().nth(1).is_some_and(|a| a == "--worker");
    // The kernel checker's runs (`leanchecker --from-export`) keep glibc's growing thresholds,
    // as the standalone `slean-kcheck` does.
    let checker = {
        let args: Vec<_> = std::env::args_os().collect();
        args.first()
            .is_some_and(|p| slean_rt::io::tool_named(p, &["leanchecker"]).is_some())
            && args.iter().skip(1).any(|a| a == "--from-export")
    };
    slean_rt::alloc::tune_system_heap(if worker {
        slean_rt::alloc::LANGUAGE_SERVER_MMAP_THRESHOLD_KIB
    } else if checker {
        slean_rt::alloc::CHECKER_MMAP_THRESHOLD_KIB
    } else {
        slean_rt::alloc::MMAP_THRESHOLD_KIB
    });
    // spec 017 FR54: part files a search-path directory's package pack holds, as `realPath` and
    // `metadata` see them. Before `run_as_tool`, so that `leanchecker`, `lake` and the other tools
    // find modules held natively as `lean` does.
    slean_lean::env::native_slean::install_pack_hooks();
    // spec 017 FR83: constants' types and values may be made when they're first read, which takes a signal handler that nobody else has.
    slean_os::late::look_around();
    // a panic's backtrace frames demangled as stock's are (object.cpp's `print_backtrace`)
    slean_lean::compiler_ir::compiler::name_demangling::install_backtrace_demangler();
    // spec 004 FR37: `bv_decide`'s in-process CaDiCaL search (spec 028 FR5), which slean-lean's
    // port calls through this registration rather than depending on CaDiCaL's C++ build.
    slean_lean::sym::bv_decide::external_in_process::set_search(cadical_search::run);
    record_invocation();
    if let Some(code) = run_as_tool() {
        return code;
    }
    slean_base::panic::install_hook();
    let mut args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let version = env!("CARGO_PKG_VERSION");
    // lean-patches/0070's command hooks, which Lean's compiled code (later on the link line) calls.
    std::hint::black_box(slean_record::entry_points());
    // spec 031 FR88: while recording, a task records into the frame of the query that spawned it.
    if slean_base::log("record").is_some() {
        carry_frames_to_tasks();
    }
    if started_as_repl(&args) {
        let rest: Vec<String> = args[1..]
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        return repl::main(&rest);
    }
    // The first word may be a command of slean's, and is no command where official Lean would compile a file of that name; one that slean itself starts
    // a process for is.
    let of_slean = args.get(1).is_some_and(|a| a == COMMAND);
    if of_slean {
        args.remove(1);
    }
    let word = args.get(1).and_then(|a| a.to_str());
    match word.filter(|word| of_slean || !names_a_file(&args[0], word)) {
        Some("--slean-version") => {
            println!("slean {}", release_version(version));
            // spec 017 FR83: whoever wonders why one machine takes more memory than another finds it here
            if args.get(2).is_some_and(|a| a == "--verbose") {
                // (as by the time of an import, before which the runtime sees to it that it's asked where somebody reads what isn't there)
                slean_rt::stack_overflow::initialize_stack_overflow();
                let when = slean_lean::env::pack_read::when_terms_are_made();
                let when =
                    when.unwrap_or_else(|| "Lean's library is in `.olean` files".to_string());
                println!("types and values in imported modules: {when}");
                // spec 004 FR94: of two programs that are timed beside each other
                println!("built: {}", env!("HOW_IT_IS_BUILT"));
            }
            return 0;
        }
        // leanprover-community/repl's protocol (spec 034).
        Some("repl") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            return repl::main(&rest);
        }
        // Many independent files checked in one warm process per header (spec 033).
        Some("check") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            return check::main(&rest);
        }
        Some("--slean-library-objects") => {
            // spec 035 FR50 (`cargo xtask slean`): `--slean-library-objects DIR THERE SEARCH`, the objects in DIR of what
            // `libleanshared` lacks in Rust of `Init` and `Std`, compiled from the IR in SEARCH, one path per line. THERE: a file with
            // the symbols that Rust defines, a line each.
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            return match library_objects(&rest) {
                Ok(()) => 0,
                Err(e) => {
                    eprintln!("slean: {e}");
                    1
                }
            };
        }
        // spec 035 FR10 (`cargo xtask slean`): `--slean-library-names SEARCH`, the names that official Lean's shared libraries have of the modules in SEARCH.
        Some("--slean-library-names") if args.len() == 3 => {
            return said(slean_ir::jit::leans::listed(&[args[2].clone().into()]));
        }
        // `--slean-library-asked SEARCH [N]`: that each of them, or of the functions each Nth one, has an answer, as a user's library asks for it: `Lean`'s modules are
        // initialized then, `Lake`'s aren't.
        #[cfg(feature = "slean-runtime")]
        Some("--slean-library-asked") if args.len() == 3 || args.len() == 4 => {
            let nth = args.get(3).and_then(|n| n.to_str()?.parse().ok());
            let search = [args[2].clone().into()];
            let asked = || slean_ir::jit::leans::asked(&search, nth.unwrap_or(1));
            return said(slean_rt::startup::init_runtime().and_then(|()| asked()));
        }
        // spec 007 FR9: every cache under its budget now, and what no version reads removed.
        Some("gc") => {
            let rest: Vec<String> = args[2..]
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            return gc::main(&rest);
        }
        _ => {}
    }
    // spec 031 FR66: the worker slean's `lake build` runs its modules in.
    #[cfg(feature = "slean-runtime")]
    if args.get(1).is_some_and(|a| a == lake_worker::FLAG) {
        return lake_worker::main();
    }
    // spec 031 FR66: a `lean` without the worker (without slean's runtime) says so,
    // and its `lake build` runs each module in a `lean` of its own (GitHub #2: asked anyway, macOS
    // printed lean's usage).
    #[cfg(not(feature = "slean-runtime"))]
    if args.get(1).is_some_and(|a| a == "--lake-worker") {
        println!("unsupported");
        return 0;
    }
    // spec 017 FR47: what the run read of regions (SLEAN_LOG=region-stats),
    // written as the process exits: Lean's shell ends with `IO.Process.exit`.
    if slean_base::log("region-stats").is_some() {
        slean_rt::ending::at_exit(write_region_stats);
    }
    // spec 017 FR83: and of what wasn't made with the constants that it asked for.
    if slean_base::log("env-loader").is_some() {
        slean_rt::ending::at_exit(|| {
            slean_base::logln!(
                "env-loader",
                "made when somebody read it, of imported constants' types and values: {} KiB",
                slean_pages::made() >> 10
            );
        });
    }
    // spec 031 FR124: the language server's watchdog defers Lean's frontend until it is needed.
    #[cfg(feature = "slean-runtime")]
    if deferred_init::is_watchdog(&args) {
        slean_rt::startup::set_initializer(deferred_init::initialize);
    }
    match slean_frontend::lean_main_with(&args) {
        Some(code) => {
            // The shell returned without `IO.Process.exit` (a failure before the frontend ran).
            write_region_stats();
            code
        }
        None => unsupported(&format!(
            "this build of slean {version} does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_INTERNAL_LINK_ARGS (see ports/slean-frontend/README.md)"
        )),
    }
}

/// Makes recording frames follow tasks (slean-record's hooks on slean-rt's task manager); with
/// Lean's C++ runtime linked, tasks do not carry frames.
pub fn carry_frames_to_tasks() -> bool {
    #[cfg(feature = "slean-runtime")]
    {
        slean_lean::reuse::batch::install_read_hooks();
        slean_rt::task_context::set_task_context_hooks(slean_record::task_context_hooks());
        true
    }
    #[cfg(not(feature = "slean-runtime"))]
    false
}

/// spec 035 FR32: what `lean --slean-version` names: the release's version, from the toolchain's
/// `slean-release.json` (its tag `v4.36.0-slean.1.9.0` names 1.9.0); in a toolchain built from a
/// checkout, `dev` and the commit its `slean-build.json` names; else the crate's version. GitHub
/// #5: every release printed `slean 0.0.0`, the workspace's crate version.
fn release_version(crate_version: &str) -> String {
    let own = Toolchain::own();
    let read = |name: &str| std::fs::read_to_string(own.as_ref()?.root().join(name)).ok();
    version_named(
        read(slean_base::releases::MANIFEST).as_deref(),
        read("slean-build.json").as_deref(),
        crate_version,
    )
}

/// [`release_version`] of the toolchain's `slean-release.json` and `slean-build.json` texts.
fn version_named(release: Option<&str>, build: Option<&str>, crate_version: &str) -> String {
    if let Some(number) = release.and_then(slean_base::releases::number_in) {
        return number;
    }
    let commit = |text: &str| {
        let build = slean_base::json::Tree::of(text).ok()?;
        Some(build.get("commit")?.as_str()?.to_string())
    };
    match build.and_then(commit) {
        Some(commit) => format!("dev ({commit})"),
        None => crate_version.to_string(),
    }
}

#[cfg(test)]
mod version_tests {
    /// spec 004 FR94: the profile that the program is of, by its own name (cargo tells a build script `release` for all that are built on it), what that
    /// has, the features and the compiler. (This test's own: `cargo test` builds with `dev`, whose directory is `debug`.)
    #[test]
    fn the_program_says_how_it_was_built() {
        let says = env!("HOW_IT_IS_BUILT");
        let [profile, options, features, rustc] = says.split("; ").collect::<Vec<_>>()[..] else {
            panic!("{says}");
        };
        let exe = std::env::current_exe().unwrap();
        let profile = profile.strip_prefix("profile ").expect(says);
        let (named, has) = profile.split_once(' ').expect(says);
        assert!(exe.iter().any(|dir| dir == named), "{says}: {exe:?}");
        // (after it, what the environment sets for the profile)
        let digest = has.split(' ').next().unwrap();
        assert_eq!(digest.len(), 8, "{says}");
        assert!(u32::from_str_radix(digest, 16).is_ok(), "{says}");
        let runtime = features.contains("slean_runtime");
        assert!(features.starts_with("features "), "{says}");
        assert_eq!(runtime, cfg!(feature = "slean-runtime"), "{says}");
        assert!(options.starts_with("options "), "{says}");
        assert!(
            !says.contains('/') && !options.contains("slean_no_crosscheck"),
            "{says}"
        );
        assert!(rustc.starts_with("rustc "), "{says}");
    }

    /// spec 035 FR32: `--slean-version` names the release (GitHub #5: `slean 0.0.0`), a checkout's
    /// build its commit, and the crate's version only when the toolchain says nothing.
    #[test]
    fn the_version_flag_names_the_release() {
        let release = r#"{"tag": "v4.36.0-slean.1.9.0", "commit": "ed5ab62071cf"}"#;
        let build = r#"{"commit": "ed5ab62071cf", "link": "all-rust"}"#;
        assert_eq!(
            super::version_named(Some(release), Some(build), "0.0.0"),
            "1.9.0"
        );
        assert_eq!(
            super::version_named(None, Some(build), "0.0.0"),
            "dev (ed5ab62071cf)"
        );
        assert_eq!(
            super::version_named(Some("not json"), None, "0.0.0"),
            "0.0.0"
        );
        assert_eq!(super::version_named(None, None, "0.0.0"), "0.0.0");
    }
}

#[cfg(test)]
mod command_name_tests {
    /// spec 004 FR26: a file called as one of slean's commands is what `lean` is asked to compile; a directory of that name, or nothing, leaves the
    /// command, and `slean` has its commands always.
    #[test]
    fn a_file_called_as_a_command_is_a_file() {
        let dir = std::env::temp_dir().join(format!("slean-command-names-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("gc")).unwrap();
        std::fs::write(dir.join("repl"), "#eval 1").unwrap();
        let named = |program: &str, word: &str| {
            super::names_a_file(program.as_ref(), dir.join(word).to_str().unwrap())
        };
        let found = [
            named("lean", "repl"),
            named("/t/bin/lean", "repl"),
            named("/t/bin/slean", "repl"),
            named("lean", "gc"),
            named("lean", "check"),
            super::names_a_file("lean".as_ref(), "--slean-version"),
        ];
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(found, [true, true, false, false, false, false]);
    }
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

/// spec 017 FR47 (`SLEAN_LOG=region-stats`), as the process exits: the regions read
/// (`region-reads <read> <relocated> <walked> <shared>`: those away from their base address, whose
/// every pointer the reader fixed, those walked to validate them, and the reads a region an earlier
/// read loaded served, spec 011 FR32), on every system.
fn write_region_stats() {
    let (read, relocated, walked, shared) = slean_olean_abi::reader::read_counts();
    slean_base::logln!(
        "region-stats",
        "region-reads {read} {relocated} {walked} {shared}"
    );
}
