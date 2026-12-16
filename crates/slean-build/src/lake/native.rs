//! The commands slean's `lake` runs natively (PORT-DESIGN.md: Lake's CLI in plain Rust on
//! slean-build's engine), each only when the Rust path gives Lake's output; any other invocation,
//! and any workspace the Rust path does not cover, goes to Lean's compiled Lake unchanged.

use super::build::{BuildOptions, Plan, Toolchain};
use super::cli_args::Invocation;
use super::workspace::Workspace;
use std::path::PathBuf;

/// Whether every package of the manifest in `dir` has a `lakefile.toml` and no `lakefile.lean`
/// (path packages at their `dir`, others under the manifest's `packagesDir`).
fn all_packages_toml(dir: &std::path::Path) -> bool {
    manifest_packages(dir).is_some_and(|pkgs| {
        pkgs.iter()
            .all(|p| p.join("lakefile.toml").is_file() && !p.join("lakefile.lean").exists())
    })
}

/// The directories of the packages the manifest in `dir` lists (`None` without a readable
/// manifest, or with an entry naming no directory).
fn manifest_packages(dir: &std::path::Path) -> Option<Vec<PathBuf>> {
    let text = std::fs::read_to_string(dir.join("lake-manifest.json")).ok()?;
    let m: serde_json::Value = serde_json::from_str(&text).ok()?;
    let packages_dir = m["packagesDir"].as_str().unwrap_or(".lake/packages");
    let Some(pkgs) = m["packages"].as_array() else {
        return Some(Vec::new());
    };
    pkgs.iter()
        .map(
            |p| match (p["type"].as_str(), p["dir"].as_str(), p["name"].as_str()) {
                (Some("path"), Some(d), _) => Some(dir.join(d)),
                (_, _, Some(n)) => Some(dir.join(packages_dir).join(n)),
                _ => None,
            },
        )
        .collect()
}

/// What slean's `lake` does with an invocation.
pub enum Lake {
    /// It ran natively, with this exit code.
    Ran(i32),
    /// Lean's compiled Lake runs it: with the original arguments, or with these when the native
    /// path already consumed input the arguments now carry (`setup-file -`'s header line).
    Delegate(Option<Vec<String>>),
    /// spec 031 FR35: its workspace needs Lake's loader, which runs in this process only inside
    /// Lean's `main` (`offer::set_in_process`): the native path runs again there, nothing built
    /// or printed yet.
    InLean,
}

/// Why an invocation goes to Lean's Lake (logged), and its replacement arguments, if any; or
/// Lake's CLI error, which the native path reports itself (spec 031 FR45).
pub(super) struct Delegated {
    why: String,
    args: Option<Vec<String>>,
    /// spec 031 FR35: the invocation needs the loader, which runs inside Lean's `main`
    /// ([`Lake::InLean`]).
    in_lean: bool,
    /// spec 031 FR45: Lake's `CliError` message, printed natively as `error: <msg>` (exit 1).
    error: Option<String>,
    /// spec 031 FR35: the in-process loader ran the command itself, with this exit code.
    ran: Option<i32>,
}

impl Delegated {
    /// Why the invocation is not run natively.
    pub(super) fn why(&self) -> &str {
        &self.why
    }

    /// The loader is needed, and it runs only inside Lean's `main`.
    pub(super) fn in_lean() -> Delegated {
        Delegated {
            why: "lake loader: inside Lean's main".into(),
            args: None,
            in_lean: true,
            error: None,
            ran: None,
        }
    }

    /// spec 031 FR45: Lake's CLI error `msg`, reported natively as Lake's `CliM` reports it.
    pub(super) fn cli(msg: impl Into<String>) -> Delegated {
        Delegated {
            why: String::new(),
            args: None,
            in_lean: false,
            error: Some(msg.into()),
            ran: None,
        }
    }

    /// spec 031 FR35: Lake's in-process loader ran the command, with exit code `code`.
    pub(super) fn ran(code: i32) -> Delegated {
        Delegated {
            why: "lake loader: ran the command".into(),
            args: None,
            in_lean: false,
            error: None,
            ran: Some(code),
        }
    }
}

impl From<super::cli_args::Unparsed> for Delegated {
    fn from(u: super::cli_args::Unparsed) -> Delegated {
        match u.0 {
            Some(msg) => Delegated::cli(msg),
            None => "arguments".into(),
        }
    }
}

impl From<String> for Delegated {
    fn from(why: String) -> Delegated {
        Delegated {
            why,
            args: None,
            in_lean: false,
            error: None,
            ran: None,
        }
    }
}

impl From<&str> for Delegated {
    fn from(why: &str) -> Delegated {
        why.to_string().into()
    }
}

/// Runs `lake <args>` natively when covered, else says how Lean's Lake gets it. Covered so far:
/// `lake build [lib targets]` and `lake setup-file` (see `setup_file`), with Lake's monitor
/// output, in workspaces whose plan slean-build supports (no executables, custom targets or
/// native code): configured by `lakefile.toml` (decoded with Lake's exact messages), or by
/// `lakefile.lean` through Lake's own loader (see `offer`); `lake env [cmd args...]` (see
/// `lake_env`); and `lake new`/`lake init` (see `init`).
pub fn try_lake(args: &[String]) -> Lake {
    // On by default since Lake's tests pass with it (95 of 95, the same build outputs as Lean's
    // Lake gives); `SLEAN_OFF=lake-native` turns it off.
    if slean_config::off("lake-native") {
        return Lake::Delegate(None);
    }
    // The native Lake is Lean v4.36's (spec 036 FR2, spec 031 FR15): another version's Lake differs
    // in the builds it covers (v4.37: a source changed during the build is an error, module-system
    // imports, traces; v4.35: no `irArts` jobs, `.olean` artifacts in setups, its trace format:
    // Lean's tests/lake query, shake, trace and noRelease on v4.35), so there every command goes to
    // that version's own Lake.
    if slean_version::TARGET.minor() != 36 {
        return Lake::Delegate(None);
    }
    match try_native(args) {
        Ok(code) => Lake::Ran(code),
        Err(d) if d.in_lean => Lake::InLean,
        Err(Delegated {
            error: Some(msg), ..
        }) => {
            log_native(args);
            eprintln!("error: {msg}");
            Lake::Ran(1)
        }
        Err(Delegated {
            ran: Some(code),
            why,
            ..
        }) => {
            log_line(&format!("delegated ({why}): lake {}", args.join(" ")));
            Lake::Ran(code)
        }
        Err(d) => {
            log_line(&format!("delegated ({}): lake {}", d.why, args.join(" ")));
            Lake::Delegate(d.args)
        }
    }
}

/// `--no-cache`/`--try-cache` (Lake's `noCache` option, the last one given), over
/// `LAKE_NO_CACHE`.
static NO_CACHE: std::sync::Mutex<Option<bool>> = std::sync::Mutex::new(None);

/// Records the `--no-cache`/`--try-cache` among `other` (the last wins).
fn note_no_cache(other: &[String]) {
    let mut rest = other.iter();
    while let Some(o) = rest.next() {
        match o.as_str() {
            "--no-cache" => *NO_CACHE.lock().unwrap_or_else(|e| e.into_inner()) = Some(true),
            "--try-cache" => *NO_CACHE.lock().unwrap_or_else(|e| e.into_inner()) = Some(false),
            o if super::cli_args::takes_arg(o) => {
                rest.next();
            }
            _ => {}
        }
    }
}

/// Lake's `Env.noCache`: `--no-cache`/`--try-cache`, else `LAKE_NO_CACHE` (a boolean).
pub(crate) fn lake_no_cache() -> bool {
    NO_CACHE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .unwrap_or_else(|| {
            env_var("LAKE_NO_CACHE")
                .as_deref()
                .and_then(env_to_bool)
                .unwrap_or(false)
        })
}

/// The native run's exit code, or why the invocation goes to Lean's Lake.
fn try_native(args: &[String]) -> Result<i32, Delegated> {
    // spec 031 FR41: Lake's usage and version (`lake`, `lake --version`), and the help `lake help
    // [cmd]` and a `-h`/`--help` among the leading options print (Lake/CLI/Main.lean's `lake`).
    if args.is_empty() || args == ["--version"] {
        let text = if args.is_empty() {
            super::help::usage()
        } else {
            super::help::ui_version_string()
        };
        println!("{text}");
        log_native(args);
        return Ok(0);
    }
    let mut inv = Invocation::parse(args)?;
    note_no_cache(&inv.opts.other);
    if !inv.opts.wants_help {
        // spec 031 FR45: `lake`'s own errors (`lakeCli`).
        match inv.command.as_deref() {
            None => return Err(Delegated::cli("missing command")),
            Some(c) if c.starts_with('+') => {
                return Err(Delegated::cli(
                    "the `+` option is an Elan feature; rerun Lake via Elan and ensure this option comes first.",
                ));
            }
            Some(c) if !super::cli_args::COMMANDS.contains(&c) => {
                return Err(Delegated::cli(format!("unknown command '{c}'")));
            }
            _ => {}
        }
    }
    if inv.opts.wants_help || inv.command.as_deref() == Some("help") {
        let text = match (inv.command.as_deref(), inv.opts.wants_help) {
            (None, _) => super::help::usage(),
            (Some(cmd), true) => super::help::help(cmd),
            // `lake.help`: the help of its first argument (`takeArgD ""`), the rest unread.
            (Some(_), false) => super::help::help(inv.args.first().map_or("", |a| a.as_str())),
        };
        println!("{text}");
        log_native(args);
        return Ok(0);
    }
    if inv.command.as_deref() == Some("env")
        && foreign_option(&inv.opts.other, OptUse::Env).is_none()
    {
        return lake_env(&inv, args);
    }
    if inv.command.as_deref() == Some("setup-file") {
        return setup_file(&mut inv, args);
    }
    if matches!(inv.command.as_deref(), Some("new" | "init")) {
        let new = inv.command.as_deref() == Some("new");
        let code = super::init::run(&mut inv, new)?;
        log_native(args);
        return Ok(code);
    }
    // spec 031 FR40: `lake shake` reads modules through Lean's environment, inside Lean's `main`.
    if inv.command.as_deref() == Some("shake") {
        let Some(lean) = super::offer::loader() else {
            return Err(Delegated::in_lean());
        };
        let code = lean.shake(args).ok_or("shake: options")?;
        log_native(args);
        return Ok(code);
    }
    // spec 031 FR50, FR51: `lake query` builds through the loaded workspace, and `lake self-check`
    // reads the installations as Lake detects them, inside Lean's `main`.
    // spec 031 FR52: `lake lean`, `samply`, `check`, `comparator` and `query-kind`, inside Lean's
    // `main`.
    if let Some(cmd @ ("lean" | "samply" | "check" | "comparator" | "query-kind")) =
        inv.command.as_deref()
    {
        let Some(lean) = super::offer::loader() else {
            return Err(Delegated::in_lean());
        };
        let code = lean
            .lean_bound(args)
            .ok_or_else(|| format!("{cmd}: options"))?;
        log_native(args);
        return Ok(code);
    }
    if let Some(cmd @ ("query" | "self-check")) = inv.command.as_deref() {
        let Some(lean) = super::offer::loader() else {
            return Err(Delegated::in_lean());
        };
        let code = if cmd == "query" {
            lean.query(args)
        } else {
            lean.self_check(args)
        };
        let code = code.ok_or_else(|| format!("{cmd}: options"))?;
        log_native(args);
        return Ok(code);
    }
    if inv.command.as_deref() == Some("translate-config") {
        let code = super::translate::run(&mut inv)?;
        log_native(args);
        return Ok(code);
    }
    if matches!(
        inv.command.as_deref(),
        Some("update" | "upgrade" | "resolve-deps")
    ) {
        let resolve = inv.command.as_deref() == Some("resolve-deps");
        let code = super::update::run(&mut inv, args, resolve)?;
        log_native(args);
        return Ok(code);
    }
    if matches!(inv.command.as_deref(), Some("exe" | "exec")) {
        return lake_exe(&inv, args);
    }
    if matches!(inv.command.as_deref(), Some("test" | "lint")) {
        let lint = inv.command.as_deref() == Some("lint");
        return lake_test(&mut inv, args, lint);
    }
    if matches!(
        inv.command.as_deref(),
        Some("clean" | "check-build" | "check-test" | "check-lint")
    ) {
        return lake_clean_or_check(&mut inv, args);
    }
    if inv.command.as_deref() == Some("cache") {
        return lake_cache(&mut inv, args);
    }
    if inv.command.as_deref() == Some("serve") {
        return lake_serve(&mut inv, args);
    }
    if matches!(inv.command.as_deref(), Some("pack" | "unpack" | "upload")) {
        return lake_pack(&mut inv, args);
    }
    if matches!(inv.command.as_deref(), Some("script" | "scripts" | "run")) {
        return lake_script(&mut inv, args);
    }
    if matches!(
        inv.command.as_deref(),
        Some("version-tags" | "reservoir-config")
    ) {
        return lake_reservoir(&mut inv, args);
    }
    if inv.command.as_deref() != Some("build") {
        return Err(format!("command {}", inv.command.as_deref().unwrap_or("none")).into());
    }
    inv.process_options()?;
    // spec 031 FR58: `--update` (`-U`) updates the manifest as the workspace loads (`loadWorkspace`
    // with `updateDeps`), as `lake resolve-deps --update` does (`--keep-toolchain` read then); the
    // build follows, its delegation relayed without the update.
    let updates = inv.opts.other.iter().any(|o| o == "--update" || o == "-U");
    if !updates {
        return native_build(&mut inv, args, args);
    }
    if let Some(o) = unhandled_option(
        &inv.opts
            .other
            .iter()
            .filter(|o| !matches!(o.as_str(), "--update" | "-U" | "--keep-toolchain"))
            .cloned()
            .collect::<Vec<_>>(),
    ) {
        return Err(format!("option {o}").into());
    }
    let mut up = inv.clone();
    up.args.clear();
    let code = super::update::run(&mut up, args, true)?;
    if code != 0 {
        return Ok(code);
    }
    let dropped = |a: &String| !matches!(a.as_str(), "--update" | "-U" | "--keep-toolchain");
    inv.opts.other.retain(dropped);
    let build_args: Vec<String> = args.iter().filter(|a| dropped(a)).cloned().collect();
    native_build(&mut inv, &build_args, args).map_err(|mut d| {
        if d.args.is_none() {
            d.args = Some(build_args.clone());
        }
        d
    })
}

/// `lake build` natively once its options are processed: `args` the command line a delegation
/// runs (without what already ran), `logged` the one the native log names.
fn native_build(
    inv: &mut Invocation,
    args: &[String],
    logged: &[String],
) -> Result<i32, Delegated> {
    if let Some(o) = unhandled_option(&inv.opts.other) {
        return Err(format!("option {o}").into());
    }
    if inv.opts.wants_help {
        return Err("option -h".into());
    }
    // (`-J` is `query`'s alone: `build` ignores it.)
    // A terminal gets Lake's ANSI mode natively (spec 031 FR23: `BuildOptions::ansi`).
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // spec 031 FR58: Lake's errors for the workspace directory and the root's configuration file
    // (`mkLoadConfig`, `resolveConfigFile`), then the root's configuration: `-f`'s, whose
    // extension gives its language, else `lakefile.lean` before `lakefile.toml`.
    check_root_config(inv)?;
    // spec 037 FR9: the CDN's assets fetched while the workspace is described.
    let _prefetch = (!inv.opts.no_build).then(|| super::cdn::prefetch(&dir));
    let Some(root_config) = toml_root_config(inv, &dir) else {
        return build_through_lake(inv, args);
    };
    let (ws, toolchain, manifest_missing) =
        match load_toml_workspace_as(&dir, root_config.as_deref()) {
            Ok(loaded) => loaded,
            Err(d) if d.error.is_some() || d.in_lean || d.ran.is_some() => return Err(d),
            // A dependency's `lakefile.lean`: Lake's loader describes the workspace.
            Err(_) => return build_through_lake(inv, args),
        };
    if !inv.opts.no_build {
        super::cdn::fill_workspace(&ws, &toolchain);
    }
    let mut plan = Plan::new_with(ws, toolchain, &inv.args, fetch_opts(inv).as_ref())
        .map_err(|e| format!("plan: {e}"))?;
    artifact_cache_unconsulted(&mut plan)?;
    old_mode_unmodeled(&plan, &inv.opts.other)?;
    lake_dynlibs_fresh(&plan)?;
    if manifest_missing {
        create_manifest(&dir, plan.ws.root())?;
    }
    log_native(logged);
    Ok(run_build(&plan, inv))
}

/// spec 031 FR29: the build caches a build fetches first (Lake's `extraDep` jobs), unless it is
/// a `--no-build` run, which fetches nothing.
fn fetch_opts(inv: &Invocation) -> Option<super::build::FetchOpts> {
    (!inv.opts.no_build).then(|| super::build::FetchOpts {
        lean_toolchain: lean_toolchain(),
        wfail: inv.opts.fail_level.unwrap_or(3) <= 2,
    })
}

/// Builds `plan` as `lake build` does: its exit code.
fn run_build(plan: &Plan, inv: &Invocation) -> i32 {
    run_build_as(plan, inv, false)
}

/// [`run_build`], or, for `exe`, as `lake exe` builds its executable: `mkBuildConfig`'s defaults,
/// the monitor on standard error (Lake's `AnsiMode` then follows standard error) and no success
/// summary (`showSuccess := false`).
/// How [`run_build_mode`] reports: `lake build`'s (Lake's output on standard output, then its
/// summary), an executable's before it runs (`lake exe`: on standard error, no summary when it
/// succeeds), or a library test driver's (`Package.test`: on standard output, no summary when it
/// succeeds).
#[derive(Clone, Copy, PartialEq, Eq)]
enum BuildMode {
    Build,
    Exe,
    TestLib,
}

fn run_build_as(plan: &Plan, inv: &Invocation, exe: bool) -> i32 {
    run_build_mode(
        plan,
        inv,
        if exe {
            BuildMode::Exe
        } else {
            BuildMode::Build
        },
    )
}

fn run_build_mode(plan: &Plan, inv: &Invocation, mode: BuildMode) -> i32 {
    let exe = mode == BuildMode::Exe;
    let quiet_success = mode != BuildMode::Build;
    // `lake build` with no targets where the root package has no default targets: Lake warns
    // (unless `--allow-empty`), fails when warnings fail (`failLv`), else builds nothing
    // ("Nothing to build.", the empty plan's summary).
    if mode == BuildMode::Build
        && inv.args.is_empty()
        && plan.ws.root().config.default_targets.is_empty()
        && !inv.opts.allow_empty
    {
        let out_rank = inv.opts.log_level.unwrap_or(if inv.opts.verbose {
            0
        } else if inv.opts.quiet {
            2
        } else {
            1
        });
        if out_rank <= 2 {
            let ansi = inv.opts.ansi.unwrap_or_else(|| {
                use std::io::IsTerminal;
                std::io::stderr().is_terminal()
            });
            let level = if ansi {
                super::ansi::chalk("33", "warning:")
            } else {
                "warning:".to_string()
            };
            eprintln!(
                "{level} no targets specified and no default targets configured\n  Note: This will be an error in a future version of Lake.\n  Hint: This warning (or error) can be suppressed with '--allow-empty'."
            );
        }
        if inv.opts.fail_level.unwrap_or(3) <= 2 {
            return 1;
        }
    }
    // Phase 2a's fork-server bases for this plan (Space memory slean/in-process-lake-build-audit.md).
    if let Some(target) = slean_config::log("import-bases") {
        target.write(&super::bases::report(plan, 8));
    }
    // spec 037 FR4: dependencies never built here come from the CDN when `SLEAN_CDN` names a
    // channel (a `--no-build` run fetches nothing).
    if !inv.opts.no_build {
        super::cdn::fill(plan);
    }
    let opts = BuildOptions {
        // spec 031 FR49.
        old: inv.opts.other.iter().any(|o| o == "--old"),
        jobs: lake_jobs(&env_var),
        rehash: inv.opts.rehash,
        no_build: inv.opts.no_build,
        verbose: inv.opts.verbose,
        quiet: inv.opts.quiet,
        dry_run: false,
        silent: false,
        lake_output: true,
        lake_stderr: exe,
        // spec 031 FR23: Lake's `AnsiMode`: forced by `--ansi`/`--no-ansi`, else on for a
        // terminal.
        ansi: inv.opts.ansi.unwrap_or_else(|| {
            use std::io::IsTerminal;
            if exe {
                std::io::stderr().is_terminal()
            } else {
                std::io::stdout().is_terminal()
            }
        }),
        fail_lv: inv.opts.fail_level.unwrap_or(3),
        out_lv: inv.opts.log_level,
        runner: None,
    };
    let report = plan.build(&opts);
    // spec 038 FR7: the library directories it built into get their region archives (when cheap).
    if report.ok() && report.built > 0 && !opts.no_build {
        crate::cli::refresh_region_archives(plan);
    }
    if quiet_success && report.ok() {
        return 0;
    }
    crate::cli::lake_summary(plan, &opts, &report)
}

/// `lake exe <exe> [args...]` (spec 031 FR27, Lake/CLI/Main.lean `exe`): the executable built
/// as `lake build` builds it (`run_build_as`), then run with the arguments after it, verbatim,
/// under the workspace's augmented environment (`Lake.env`); Lake's exit code is its. A
/// `lakefile.lean` workspace is planned from its recorded description (FR26) only: Lake's `exe`
/// does not describe its workspace, so without a record Lake runs the whole command.
fn lake_exe(inv: &Invocation, args: &[String]) -> Result<i32, Delegated> {
    if let Some(o) = foreign_option(&inv.opts.other, OptUse::Build) {
        return Err(format!("option {o}").into());
    }
    // A later `-h` and `-J` are ignored, as Lake ignores them; `-f` is the load's.
    // `takeArg "executable target"`, before anything is loaded.
    let Some((spec, exe_args)) = inv.args.split_first() else {
        return Err(Delegated::cli("missing executable target"));
    };
    let loaded = load_recorded_or_toml(inv, args, "exe")?;
    run_exe_target(inv, args, spec, exe_args, loaded)
}

/// The workspace of a command that does not describe it (`exe`, `test`, `lint`, …): its
/// `lakefile.toml` files decoded, or a `lakefile.lean` workspace's description (FR26: the one a
/// build recorded, else Lake's loader run in process, printing what Lake's load prints: spec 031
/// FR35, FR45); and whether its manifest is missing. With `-K`/`-R`, which change what the
/// elaboration makes, the loader always runs. A load the loader runs the command for instead
/// gives its exit code ([`Delegated::ran`]).
fn load_recorded_or_toml(
    inv: &Invocation,
    args: &[String],
    what: &str,
) -> Result<(Workspace, Toolchain, bool), Delegated> {
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    check_root_config(inv)?;
    // A `-f` TOML file is decoded here as `lakefile.toml` is.
    let toml_root = match inv.opts.config_file.as_deref() {
        None => (!needs_lake_loader(&dir)).then_some(None),
        Some(rel) if rel.ends_with(".toml") => Some(Some(rel)),
        Some(_) => None,
    };
    let updates = inv.opts.other.iter().any(|o| {
        matches!(
            o.as_str(),
            "--update" | "-U" | "--packages" | "--keep-toolchain"
        )
    });
    if let Some(root_config) = toml_root
        && !updates
    {
        // Every package by `lakefile.toml`: decoded here. Whatever that decoding leaves to Lake
        // (a dependency's `lakefile.lean`, a configuration error) goes to the loader below.
        match load_toml_workspace_as(&dir, root_config) {
            Ok(loaded) => return Ok(loaded),
            Err(d) if d.error.is_some() || d.in_lean || d.ran.is_some() => return Err(d),
            Err(_) => {}
        }
    }
    {
        let sysroot = lake_sysroot().ok_or_else(|| format!("{what}: no sysroot"))?;
        let changes_load = inv.opts.config_file.is_some() || changes_load(inv);
        let offer = if changes_load {
            super::offer::offer(args)
        } else {
            super::offer::offer_cached(args, &dir, &sysroot)
        };
        match offer {
            super::offer::Offer::Ran(code) => Err(Delegated::ran(code)),
            super::offer::Offer::InLean => Err(Delegated::in_lean()),
            super::offer::Offer::Described(p) => {
                // The root's configuration is the one `-f` names, if any.
                let toolchain = lake_toolchain(&p.description.root)?;
                let ws = Workspace::load_described_rooted(
                    &p.description.root,
                    inv.opts.config_file.as_deref().map(std::path::Path::new),
                    &p.description,
                    &toolchain.lake,
                )
                .map_err(|e| format!("workspace: {e}"))?;
                Ok((ws, toolchain, false))
            }
        }
    }
}

/// spec 031 FR54: `run` on Lake's loader in this process (inside Lean's `main`; outside it, the
/// native path runs again there): its exit code, logged as native; `None` from the loader goes
/// to Lake.
fn in_process(
    args: &[String],
    run: impl FnOnce(&dyn super::offer::InProcess) -> Option<i32>,
    what: &str,
) -> Result<i32, Delegated> {
    let Some(lean) = super::offer::loader() else {
        return Err(Delegated::in_lean());
    };
    match run(lean) {
        Some(code) => {
            log_native(args);
            Ok(code)
        }
        None => Err(format!("{what}: the loader declined").into()),
    }
}

/// The options of `inv` that decide Lake's load and its log (`-d`, `-f`, `-K`, `-R`,
/// `--update`, `--packages`, `--keep-toolchain`, `--no-cache`/`--try-cache`, `-q`/`-v`,
/// `--log-level`), for a command line the loader runs in their stead.
fn load_option_args(inv: &Invocation) -> Vec<String> {
    let mut out = Vec::new();
    if let Some(d) = &inv.opts.root_dir {
        out.extend(["-d".to_string(), d.clone()]);
    }
    if let Some(f) = &inv.opts.config_file {
        out.extend(["-f".to_string(), f.clone()]);
    }
    let mut rest = inv.opts.other.iter();
    while let Some(o) = rest.next() {
        match o.as_str() {
            "-K" | "--packages" => {
                out.push(o.clone());
                out.extend(rest.next().cloned());
            }
            "-R" | "--reconfigure" | "--update" | "-U" | "--keep-toolchain" | "--no-cache"
            | "--try-cache" => out.push(o.clone()),
            o if super::cli_args::takes_arg(o) => {
                rest.next();
            }
            _ => {}
        }
    }
    if inv.opts.quiet {
        out.push("-q".into());
    } else if inv.opts.verbose {
        out.push("-v".into());
    }
    if let Some(l) = inv.opts.log_level {
        out.push(format!(
            "--log-level={}",
            ["trace", "info", "warning", "error"][usize::from(l.min(3))]
        ));
    }
    out
}

/// Whether an option changes Lake's load of the workspace (`mkLoadConfig`): `-K`, `-R`,
/// `--update`/`-U`, `--packages`, `--keep-toolchain`.
fn changes_load(inv: &Invocation) -> bool {
    inv.opts.other.iter().any(|o| {
        matches!(
            o.as_str(),
            "-K" | "-R" | "--reconfigure" | "--update" | "-U" | "--packages" | "--keep-toolchain"
        )
    })
}

/// spec 031 FR58: the root's configuration when it is a `lakefile.toml` (`resolveConfigFile`): `-f`'s
/// file when its extension is `.toml` (or, without one, when `<f>.lean` does not exist: `<f>.toml`),
/// `Some(None)` for the default `lakefile.toml` (no `lakefile.lean`); `None` for a `lakefile.lean`
/// root, which Lake's loader reads. [`check_root_config`] has reported a missing one.
fn toml_root_config(inv: &Invocation, dir: &std::path::Path) -> Option<Option<String>> {
    match inv.opts.config_file.as_deref() {
        None => (!needs_lake_loader(dir)).then_some(None),
        Some(f) => match std::path::Path::new(f).extension().and_then(|e| e.to_str()) {
            Some("toml") => Some(Some(f.to_string())),
            Some(_) => None,
            None if dir.join(format!("{f}.lean")).exists() => None,
            None => Some(Some(format!("{f}.toml"))),
        },
    }
}

/// spec 031 FR45: Lake's `mkLoadConfig` and `resolveConfigFile` errors for the root: a missing
/// workspace directory (`-d`), a missing configuration file, one with an unsupported extension
/// (`-f`), and none with a supported one.
pub(super) fn check_root_config(inv: &Invocation) -> Result<(), Delegated> {
    let root = inv.opts.root_dir.as_deref().unwrap_or(".");
    let Ok(ws_dir) = std::fs::canonicalize(root) else {
        return Err(Delegated::cli(format!(
            "workspace directory not found: {root}"
        )));
    };
    let rel = inv.opts.config_file.as_deref().unwrap_or("lakefile");
    let file = ws_dir.join(rel);
    match std::path::Path::new(rel)
        .extension()
        .and_then(|e| e.to_str())
    {
        Some(ext) => {
            let Ok(real) = std::fs::canonicalize(&file) else {
                return Err(Delegated::cli(format!(
                    "[root]: configuration file not found: {}",
                    file.display()
                )));
            };
            if ext != "lean" && ext != "toml" {
                return Err(Delegated::cli(format!(
                    "[root]: configuration has unsupported file extension: {}",
                    real.display()
                )));
            }
        }
        None => {
            let lean = file.with_extension("lean");
            let toml = file.with_extension("toml");
            if !lean.exists() && !toml.exists() {
                return Err(Delegated::cli(format!(
                    "[root]: no configuration file with a supported extension:\n{}\n{}",
                    lean.display(),
                    toml.display()
                )));
            }
        }
    }
    Ok(())
}

/// [`lake_exe`]'s build and run of the executable `spec` (`exe` or `pkg/exe`) with `exe_args`,
/// in the loaded workspace: Lake's `exe` (and `Package.test`/`Package.lint` with an executable
/// driver).
fn run_exe_target(
    inv: &Invocation,
    args: &[String],
    spec: &str,
    exe_args: &[String],
    (ws, toolchain, manifest_missing): (Workspace, Toolchain, bool),
) -> Result<i32, Delegated> {
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // `parseExeTargetSpec` (Lake/CLI/Build.lean): `exe` (the first package's of that name) or
    // `[@]pkg/exe`; its errors after the load (a missing manifest created first).
    let after_load = |ws: &Workspace, msg: String| -> Delegated {
        if manifest_missing && let Err(d) = create_manifest(&dir, ws.root()) {
            return d.into();
        }
        Delegated::cli(msg)
    };
    let parts: Vec<&str> = spec.split('/').collect();
    let found = match parts[..] {
        [e] => {
            let name = super::config::legal_or_simple_name(e);
            ws.packages.iter().find_map(|p| {
                p.config
                    .lean_exes
                    .iter()
                    .find(|x| x.name == name)
                    .map(|_| p)
            })
        }
        [pkg, e] => {
            let pkg = pkg.strip_prefix('@').unwrap_or(pkg);
            let Some(p) = parse_package_spec(&ws, pkg) else {
                return Err(after_load(&ws, format!("unknown package `{pkg}`")));
            };
            let name = super::config::legal_or_simple_name(e);
            p.config
                .lean_exes
                .iter()
                .any(|x| x.name == name)
                .then_some(p)
        }
        _ => {
            return Err(after_load(
                &ws,
                format!("invalid target specifier '{spec}' (too many '/')"),
            ));
        }
    };
    let Some(exe_pkg) = found else {
        return Err(after_load(&ws, format!("unknown executable {spec}")));
    };
    let exe_name = parts[parts.len() - 1];
    let spec = &format!("{}/{exe_name}", exe_pkg.base_name);
    let vars = augmented_env(Some(&ws)).map_err(|e| e.delegated("exe: environment"))?;
    if !inv.opts.no_build {
        super::cdn::fill_workspace(&ws, &toolchain);
    }
    let mut plan = Plan::new_with(ws, toolchain, &[spec.to_string()], fetch_opts(inv).as_ref())
        .map_err(|e| format!("plan: {e}"))?;
    artifact_cache_unconsulted(&mut plan)?;
    old_mode_unmodeled(&plan, &inv.opts.other)?;
    lake_dynlibs_fresh(&plan)?;
    let [exe] = plan.exes.as_slice() else {
        return Err("exe: not one executable planned".into());
    };
    let file = path_str(&exe.file);
    if manifest_missing {
        create_manifest(&dir, plan.ws.root())?;
    }
    log_native(args);
    let code = run_build_as(&plan, inv, true);
    if code != 0 {
        return Ok(code);
    }
    Ok(spawn_with_env(&file, exe_args, &vars))
}

/// `Lake.Env.lakeCache?` (Lake/Config/Env.lean `addCacheDirs`): `LAKE_CACHE_DIR` (empty: none),
/// else the elan toolchain's (`ELAN_HOME` set, `ELAN` not blank: `toolchains/<toolchain>/lake/cache`
/// of Lake's toolchain, `ELAN_TOOLCHAIN` else this Lean's), else the system cache's `lake`
/// (`XDG_CACHE_HOME`, else `~/.cache`).
/// `Env.lakeSystemCache?` (`addCacheDirs`): `LAKE_CACHE_DIR` when set (none when empty), else
/// the system's (`XDG_CACHE_HOME`, else `~/.cache`, then `lake`), whatever the toolchain.
fn lake_system_cache(env_var: &dyn Fn(&str) -> Option<String>) -> Option<PathBuf> {
    match env_var("LAKE_CACHE_DIR") {
        Some(d) if d.is_empty() => return None,
        Some(d) => return Some(PathBuf::from(d)),
        None => {}
    }
    let cache_home = env_var("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| env_var("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
    Some(cache_home.join("lake"))
}

/// `Workspace.lakeCache` (`computeLakeCache`): a bootstrap root's is the system cache, any other
/// root's the environment's (`lakeCache?`); else the root's `.lake/cache`.
fn ws_lake_cache(ws: &Workspace) -> PathBuf {
    let root = ws.root();
    let env_cache = if root.config.bootstrap {
        lake_system_cache(&env_var)
    } else {
        lake_env_cache(&env_var)
    };
    env_cache.unwrap_or_else(|| root.dir.join(".lake").join("cache"))
}

fn lake_env_cache(env_var: &dyn Fn(&str) -> Option<String>) -> Option<PathBuf> {
    match env_var("LAKE_CACHE_DIR") {
        Some(d) if d.is_empty() => return None,
        Some(d) => return Some(PathBuf::from(d)),
        None => {}
    }
    if let Some(home) = env_var("ELAN_HOME")
        && !env_var("ELAN")
            .unwrap_or_else(|| "elan".into())
            .trim()
            .is_empty()
    {
        let toolchain = env_var("ELAN_TOOLCHAIN").unwrap_or_else(lean_toolchain);
        if !toolchain.is_empty() {
            // `ElanInstall.toolchainDir`: the name with `/` as `--` and `:` as `---`.
            let dir = toolchain.replace('/', "--").replace(':', "---");
            return Some(
                PathBuf::from(home)
                    .join("toolchains")
                    .join(dir)
                    .join("lake")
                    .join("cache"),
            );
        }
    }
    let cache_home = env_var("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| env_var("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
    Some(cache_home.join("lake"))
}

/// `lake cache …` natively (spec 031 FR31, Lake/CLI/Main.lean `cacheCli`): `clean` (the
/// workspace's cache directory removed: `Workspace.lakeCache`, the environment's else the root
/// package's `.lake/cache`; without a workspace configuration, the environment's) and `services`
/// (the names of the cache services the system configuration declares: Reservoir's without one). The
/// other subcommands, a system configuration to decode, and the error cases go to Lake.
fn lake_cache(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    inv.process_options()?;
    // `--no-overwrite`, `--force-overwrite` (`overwrite?`) and `--package` are the cache
    // subcommands'; any other option is Lake's.
    let (mut overwrite, mut package): (Option<bool>, Option<String>) = (None, None);
    // The transfer options (spec 031 FR44), as `lakeLongOption` reads them; a value Lake would
    // report (an invalid repository, platform or revision count) or normalize (a toolchain) is
    // Lake's.
    use super::cache_service::Scope;
    let mut co = super::cache_service::Opts {
        max_revs: 100,
        ..Default::default()
    };
    let mut transfer_opts = false;
    let mut kept = Vec::new();
    let mut other = std::mem::take(&mut inv.opts.other).into_iter();
    while let Some(o) = other.next() {
        match o.as_str() {
            "--no-overwrite" => overwrite = Some(false),
            "--force-overwrite" => overwrite = Some(true),
            "--package" => package = other.next(),
            "--service" | "--scope" | "--repo" | "--platform" | "--toolchain" | "--rev"
            | "--max-revs" => {
                transfer_opts = true;
                let v = other.next().unwrap_or_default();
                match o.as_str() {
                    "--service" => co.service = Some(v),
                    "--scope" => co.scope = Some(Scope::Str(v)),
                    "--repo" => {
                        // `validateRepo?`, with Lake's messages (sic).
                        let parts: Vec<&str> = v.split('/').collect();
                        let err = if !v
                            .chars()
                            .all(|c| c.is_ascii_alphanumeric() || "-_./".contains(c))
                        {
                            Some("invalid characters in repository name")
                        } else if parts.len() != 2 {
                            Some("invalid repository name; must contain exactly one '/'")
                        } else if parts[0].len() > 39 {
                            Some(
                                "invalid repository name; owner must be at most 390 characters long",
                            )
                        } else if parts[1].len() > 100 {
                            Some(
                                "invalid repository name; owner must be at most 100 characters long",
                            )
                        } else {
                            None
                        };
                        if let Some(e) = err {
                            return Err(Delegated::cli(e));
                        }
                        co.scope = Some(Scope::Repo(v));
                    }
                    "--platform" => {
                        if v.chars().count() > 100 {
                            return Err(Delegated::cli(
                                "invalid platform; platform is expected to be at most 100 characters long",
                            ));
                        }
                        co.platform = Some(v);
                    }
                    "--toolchain" => {
                        // `CacheToolchain.ofString`: `normalizeToolchain`; empty is none.
                        let v = if v.is_empty() {
                            v
                        } else {
                            super::cache_service::normalize_toolchain(&v)
                        };
                        if v.chars().count() > 256 {
                            return Err(Delegated::cli(
                                "invalid toolchain version; toolchain is expected to be at most 256 characters long",
                            ));
                        }
                        co.toolchain = Some(v);
                    }
                    "--rev" => co.rev = Some(v),
                    "--max-revs" => {
                        // `String.toNat?`.
                        if v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()) {
                            return Err(Delegated::cli(
                                "argument to `--max-revs` should be a natural number",
                            ));
                        }
                        co.max_revs = v.parse().unwrap_or(u64::MAX);
                    }
                    _ => return Err(format!("cache: {o}").into()),
                }
            }
            "--force-download" => {
                transfer_opts = true;
                co.force_download = true;
            }
            "--mappings-only" => {
                transfer_opts = true;
                co.mappings_only = true;
            }
            "--download-arts" => {
                transfer_opts = true;
                co.mappings_only = false;
            }
            // The load's (`-K`, `-R`, `--update`, …) stay for it; Lake ignores the rest here.
            o => {
                kept.push(o.to_string());
                if super::cli_args::takes_arg(o) {
                    kept.extend(other.next());
                }
            }
        }
    }
    drop(other);
    if let Some(o) = foreign_option(&kept, OptUse::Load) {
        return Err(format!("option {o}").into());
    }
    inv.opts.other = kept;
    // A later `-h` and `-J` are ignored, as Lake ignores them; `-f` is the load's.
    let (sub, rest) = match inv.args.split_first() {
        Some((s, r)) => (s.to_string(), r.to_vec()),
        None => return Err(Delegated::cli("missing command")),
    };
    let sub = sub.as_str();
    if matches!(sub, "get" | "put" | "put-staged") {
        co.overwrite = overwrite;
        co.package = package;
        co.fail_on_warning = inv.opts.fail_level.is_some_and(|l| l <= 2);
        return lake_cache_transfer(inv, args, sub, &rest, co);
    }
    // The other subcommands ignore the transfer options, but `unstage` and `add`, which record
    // mappings under a service and remote scope.
    let _ = transfer_opts;
    if matches!(sub, "stage" | "unstage" | "add") {
        return lake_cache_files(inv, args, sub, &rest, overwrite, package, &co);
    }
    if sub == "help" {
        // `cache.help`: the help of its first argument.
        println!(
            "{}",
            super::help::help_cache(rest.first().map_or("", |a| a.as_str()))
        );
        log_native(args);
        return Ok(0);
    }
    if !matches!(sub, "clean" | "services") {
        return Err(Delegated::cli(format!("unknown command '{sub}'")));
    }
    // `noArgsRem`.
    if !rest.is_empty() {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            rest.join(" ")
        )));
    }
    // (`clean` and `services` ignore `--package` and the overwrite options, as Lake does.)
    match sub {
        "clean" => {
            let root = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
            let env_cache = lake_env_cache(&env_var);
            let has_config = super::config::find_config_file(&root, None).is_some();
            let dir = match (has_config, env_cache) {
                (true, c) => c.unwrap_or_else(|| root.join(".lake").join("cache")),
                (false, Some(c)) => c,
                // "no cache to delete; …": Lake reports it.
                (false, None) => return Err("cache clean: no cache".into()),
            };
            if let Err(e) = std::fs::remove_dir_all(&dir)
                && e.kind() != std::io::ErrorKind::NotFound
            {
                return Err(format!("cache clean: {}: {e}", dir.display()).into());
            }
            log_native(args);
            Ok(0)
        }
        "services" => {
            // `loadLakeConfig`: the system configuration's services in its order, Reservoir's
            // added unless declared (Reservoir's alone without one); one Lake would report
            // errors in is Lake's.
            let cfg = super::cache_service::load_lake_config()
                .map_err(|e| format!("cache services: {}", e.0))?;
            log_native(args);
            for n in cfg.names() {
                println!("{n}");
            }
            Ok(0)
        }
        _ => Err(format!("cache {sub}: not covered").into()),
    }
}

/// `lake cache get [<mappings>]`, `lake cache put <mappings>` and `lake cache put-staged <dir>`
/// natively (spec 031 FR44, `super::cache_service`), their log at the out level. A system
/// configuration Lake would report, a missing or extra argument, and a package not in the
/// workspace go to Lake.
fn lake_cache_transfer(
    inv: &Invocation,
    args: &[String],
    sub: &str,
    rest: &[String],
    co: super::cache_service::Opts,
) -> Result<i32, Delegated> {
    use super::cache_service as cs;
    // `takeArg` and `noArgsRem`, before anything is loaded.
    if sub != "get" && rest.is_empty() {
        let what = if sub == "put" {
            "mappings"
        } else {
            "staging directory"
        };
        return Err(Delegated::cli(format!("missing {what}")));
    }
    if rest.len() > 1 {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            rest[1..].join(" ")
        )));
    }
    let mut log = cs::Log {
        min: inv.opts.log_level.unwrap_or(if inv.opts.verbose {
            0
        } else if inv.opts.quiet {
            2
        } else {
            1
        }),
    };
    let cfg = cs::load_lake_config().map_err(|e| format!("cache {sub}: {}", e.0))?;
    let code = |r: Result<(), cs::Failed>| i32::from(r.is_err());
    if sub == "put-staged" {
        // No workspace: the staging directory holds the artifacts and their mappings.
        let early = if co.rev.is_none() {
            Some("the `--rev` option must be set")
        } else if co.scope.is_none() {
            Some("the `--scope` or `--repo` option must be set")
        } else if co.package.is_some() {
            Some("the `--package` option does nothing for `cache put-staged`")
        } else {
            None
        };
        log_native(args);
        if let Some(e) = early {
            log.error(e);
            return Ok(1);
        }
        let dir = PathBuf::from(&rest[0]);
        let r = cs::upload_service(&mut log, co.service.as_deref(), &cfg).and_then(|s| {
            cs::put_core(
                &mut log,
                co.rev.as_deref().unwrap_or_default(),
                &dir.join("outputs.jsonl"),
                &dir,
                &s,
                co.scope.as_ref().expect("checked"),
                co.platform.as_deref().unwrap_or(""),
                co.toolchain.as_deref().unwrap_or(""),
            )
        });
        return Ok(code(r));
    }
    if sub == "put" {
        let early = if co.scope.is_none() {
            Some("the `--scope` or `--repo` option must be set".to_string())
        } else if co.rev.is_some() {
            Some("the `--rev` option is not supported for `cache put`; to upload artifacts for different revisions, use the staging workflow, e.g., `lake cache stage` and `lake cache put-staged`".to_string())
        } else {
            None
        };
        if let Some(e) = early {
            log_native(args);
            log.error(&e);
            return Ok(1);
        }
    }
    let root_dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    let (ws, toolchain, manifest_missing) =
        load_recorded_or_toml(inv, args, &format!("cache {sub}"))?;
    let pkgs: Vec<cs::Pkg> = ws
        .packages
        .iter()
        .map(|p| {
            let name = super::workspace::display_unescaped(&p.base_name);
            cs::Pkg {
                dir: p.dir.clone(),
                cache_scope: name.clone(),
                reservoir_scope: (!p.scope.is_empty()).then(|| {
                    cs::Scope::Str(format!(
                        "{}/{}",
                        p.scope,
                        super::workspace::display_unescaped(&p.config.orig_name)
                    ))
                }),
                pretty_name: name,
                platform_independent: p.config.lean.platform_independent == Some(true),
                no_toolchain: p.config.fixed_toolchain || p.config.bootstrap,
            }
        })
        .collect();
    let pkg = match &co.package {
        None => None,
        Some(spec) => {
            let found = parse_package_spec(&ws, spec).map(|p| p.ws_idx);
            match found {
                Some(i) => Some(i),
                None => {
                    if manifest_missing {
                        create_manifest(&root_dir, ws.root())?;
                    }
                    return Err(Delegated::cli(format!("unknown package `{spec}`")));
                }
            }
        }
    };
    if manifest_missing {
        create_manifest(&root_dir, ws.root())?;
    }
    log_native(args);
    let cache = workspace_cache_dir(&ws.root().dir);
    let cache_toolchain = env_var("ELAN_TOOLCHAIN").unwrap_or_else(lean_toolchain);
    if sub == "get" {
        let r = cs::get(
            &mut log,
            rest.first().map(String::as_str),
            &co,
            &cache,
            &pkgs,
            pkg,
            &cfg,
            &cache_toolchain,
            &toolchain.target,
        );
        return Ok(code(r));
    }
    let p = &pkgs[pkg.unwrap_or(0)];
    let platform = if p.platform_independent {
        String::new()
    } else {
        co.platform
            .clone()
            .unwrap_or_else(|| toolchain.target.clone())
    };
    let tc = if p.no_toolchain {
        String::new()
    } else {
        co.toolchain.clone().unwrap_or(cache_toolchain)
    };
    let r = cs::upload_service(&mut log, co.service.as_deref(), &cfg).and_then(|s| {
        let rev = cs::package_rev(&mut log, &p.dir, co.fail_on_warning)?;
        cs::put_core(
            &mut log,
            &rev,
            &PathBuf::from(&rest[0]),
            &cache.join("artifacts"),
            &s,
            co.scope.as_ref().expect("checked"),
            &platform,
            &tc,
        )
    });
    Ok(code(r))
}

/// The workspace's cache directory (`Workspace.lakeCache`): the environment's, else the root
/// package's `.lake/cache`.
fn workspace_cache_dir(root: &std::path::Path) -> PathBuf {
    lake_env_cache(&env_var).unwrap_or_else(|| root.join(".lake").join("cache"))
}

/// `lake cache stage <mappings> <dir>`, `lake cache unstage <dir> [pkg]` and
/// `lake cache add <mappings>` natively (spec 031 FR31, `super::cache_cmd`): the mapped artifacts
/// copied from the cache to a staging directory (with the mappings, `outputs.jsonl`), or back
/// into the cache with their mappings recorded under the package's scope, or the mappings alone
/// recorded. A missing artifact fails as Lake's does (its errors, exit 1); a mapping file or an
/// output Lake would warn about, a cache service, a remote scope, a missing argument and
/// "no workspace configuration" go to Lake.
fn lake_cache_files(
    inv: &Invocation,
    args: &[String],
    sub: &str,
    rest: &[String],
    overwrite: Option<bool>,
    package: Option<String>,
    co: &super::cache_service::Opts,
) -> Result<i32, Delegated> {
    use super::cache_cmd::{Copied, copy_file, output_descrs, write_map_as};
    // `unstage` and `add`: `--scope`/`--repo` need `--service`, a service of the system
    // configuration (checked after the workspace's load, as Lake does).
    let service_check =
        |ws: &Workspace, manifest_missing: bool| -> Result<Option<String>, Delegated> {
            let fail = |msg: String| -> Result<Option<String>, Delegated> {
                if manifest_missing {
                    create_manifest(
                        &PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or(".")),
                        ws.root(),
                    )?;
                }
                Err(Delegated::cli(msg))
            };
            if co.scope.is_some() && co.service.is_none() {
                return fail("`--scope` and `--repo` require `--service`".into());
            }
            let Some(name) = &co.service else {
                return Ok(None);
            };
            let cfg = super::cache_service::load_lake_config()
                .map_err(|e| format!("cache {sub}: {}", e.0))?;
            if cfg.find(name).is_none() {
                return fail(super::cache_service::service_not_found(name, &cfg));
            }
            Ok(Some(name.clone()))
        };
    // `takeArg`, `takeArg?` and `noArgsRem`, before anything is loaded.
    let (needed, optional): (&[&str], usize) = match sub {
        "stage" => (&["mappings", "staging directory"], 0),
        "unstage" => (&["staging directory"], 1),
        _ => (&["mappings"], 0),
    };
    if let Some(what) = needed.get(rest.len()) {
        return Err(Delegated::cli(format!("missing {what}")));
    }
    if rest.len() > needed.len() + optional {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            rest[needed.len() + optional..].join(" ")
        )));
    }
    let root = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // `stage` needs only a cache: the workspace's when it has a configuration (its root's, not
    // loaded further), else the system's; `unstage` and `add` load the workspace.
    let cache = if sub == "stage" {
        if std::fs::canonicalize(&root).is_err() {
            return Err(Delegated::cli(format!(
                "workspace directory not found: {}",
                root.display()
            )));
        }
        let rel = inv.opts.config_file.as_deref().unwrap_or("lakefile");
        let file = root.join(rel);
        let exists = if std::path::Path::new(rel).extension().is_some() {
            file.exists()
        } else {
            file.with_extension("lean").exists() || file.with_extension("toml").exists()
        };
        if exists {
            workspace_cache_dir(&root)
        } else if let Some(c) = lake_env_cache(&env_var) {
            c
        } else {
            return Err(Delegated::cli(
                "no workspace configuration found and no system cache detected",
            ));
        }
    } else {
        check_root_config(inv)?;
        workspace_cache_dir(&root)
    };
    let load_map = |f: &std::path::Path| -> Result<Vec<super::cache_cmd::Entry>, Delegated> {
        super::cache_cmd::load_map_lake(f).map_err(|e| match e {
            super::cache_cmd::MapError::Lake(m) => Delegated::cli(m),
            super::cache_cmd::MapError::Other(m) => format!("cache {sub}: {m}").into(),
        })
    };
    match (sub, rest) {
        ("stage", [mappings, staging]) if package.is_none() => {
            let (mappings, staging) = (PathBuf::from(mappings), PathBuf::from(staging));
            let entries = load_map(&mappings)?;
            let descrs = output_descrs(&entries).map_err(|e| format!("cache stage: {e}"))?;
            log_native(args);
            std::fs::create_dir_all(&staging).map_err(|e| format!("cache stage: {e}"))?;
            // The mapping file was just read: a failed copy is the IO error's (Lake's message).
            if let Copied::Failed(e) = copy_file(&mappings, &staging.join("outputs.jsonl")) {
                eprintln!("error: {e}");
                return Ok(1);
            }
            let overwrite = overwrite.unwrap_or(false);
            let mut ok = true;
            for rel in descrs {
                let (from, to) = (cache.join("artifacts").join(&rel), staging.join(&rel));
                if !overwrite && to.exists() {
                    continue;
                }
                match copy_file(&from, &to) {
                    Copied::Ok => {}
                    Copied::Missing => {
                        eprintln!("error: artifact not found in cache: {}", from.display());
                        ok = false;
                    }
                    Copied::Failed(e) => {
                        eprintln!("error: failed to copy artifact: {e}");
                        ok = false;
                    }
                }
            }
            if !ok {
                eprintln!("error: failed to copy all outputs to the staging directory");
                return Ok(1);
            }
            Ok(0)
        }
        ("unstage", [staging, pkg @ ..]) if pkg.len() <= 1 && package.is_none() => {
            let (ws, _, manifest_missing) = load_recorded_or_toml(inv, args, "cache unstage")?;
            let scope = scope_of(&ws, pkg.first())?;
            let service = service_check(&ws, manifest_missing)?;
            let staging = PathBuf::from(staging);
            let entries = load_map(&staging.join("outputs.jsonl"))?;
            let descrs = output_descrs(&entries).map_err(|e| format!("cache unstage: {e}"))?;
            if manifest_missing {
                create_manifest(&root, ws.root())?;
            }
            log_native(args);
            let art_dir = cache.join("artifacts");
            std::fs::create_dir_all(&art_dir).map_err(|e| format!("cache unstage: {e}"))?;
            let overwrite = overwrite.unwrap_or(false);
            let mut ok = true;
            for rel in descrs {
                let (to, from) = (art_dir.join(&rel), staging.join(&rel));
                if to.exists() {
                    if overwrite {
                        // Cache artifacts are read-only: the old one goes first.
                        let _ = std::fs::remove_file(&to);
                    } else {
                        continue;
                    }
                }
                match copy_file(&from, &to) {
                    Copied::Ok => {}
                    Copied::Missing => {
                        eprintln!(
                            "error: output artifact not found in staging directory: {}",
                            from.display()
                        );
                        ok = false;
                    }
                    Copied::Failed(e) => {
                        eprintln!("error: failed to copy artifact: {e}");
                        ok = false;
                    }
                }
            }
            if !ok {
                eprintln!("error: failed to copy all outputs to the staging directory");
                return Ok(1);
            }
            write_map_as(
                &cache,
                &scope,
                &entries,
                service.as_deref(),
                co.scope.as_ref(),
                overwrite,
            )
            .map_err(|e| format!("cache unstage: {e}"))?;
            Ok(0)
        }
        ("add", [mappings]) => {
            let (ws, _, manifest_missing) = load_recorded_or_toml(inv, args, "cache add")?;
            let scope = scope_of(&ws, package.as_ref())?;
            let service = service_check(&ws, manifest_missing)?;
            let entries = load_map(&PathBuf::from(mappings))?;
            if manifest_missing {
                create_manifest(&root, ws.root())?;
            }
            log_native(args);
            write_map_as(
                &cache,
                &scope,
                &entries,
                service.as_deref(),
                co.scope.as_ref(),
                overwrite.unwrap_or(true),
            )
            .map_err(|e| format!("cache add: {e}"))?;
            Ok(0)
        }
        _ => Err(format!("cache {sub}: arguments").into()),
    }
}

/// `parsePackageSpec` (Lake/CLI/Build.lean): the root for an empty spec, else the package of that
/// legal name.
fn parse_package_spec<'w>(ws: &'w Workspace, spec: &str) -> Option<&'w super::workspace::Package> {
    if spec.is_empty() {
        return Some(ws.root());
    }
    let name = super::config::legal_or_simple_name(spec);
    ws.packages.iter().find(|p| p.base_name == name)
}

/// `Package.cacheScope` of the package `spec` names (`parsePackageSpec`), else the root's.
fn scope_of(ws: &Workspace, spec: Option<&String>) -> Result<String, Delegated> {
    let pkg = match spec {
        None => ws.root(),
        Some(s) => parse_package_spec(ws, s)
            .ok_or_else(|| Delegated::cli(format!("unknown package `{s}`")))?,
    };
    Ok(super::workspace::display_unescaped(&pkg.base_name))
}

/// `lake clean [pkg...]` (`Workspace.clean`, `Package.clean`: each package's build directory
/// removed, every package's without arguments) and `lake check-build`, `lake check-test`,
/// `lake check-lint` (exit 0 when the root package has default targets, a test driver, a lint
/// driver or builtin linting; else 1), natively (spec 031 FR30). A workspace without its manifest
/// (Lake creates it, saying so), an unknown package, or a `lakefile.lean` workspace without a
/// recorded description go to Lake.
fn lake_clean_or_check(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    let cmd = inv.command.clone().unwrap_or_default();
    inv.process_options()?;
    if let Some(o) = foreign_option(&inv.opts.other, OptUse::Load) {
        return Err(format!("option {o}").into());
    }
    // A later `-h` and `-J` are ignored, as Lake ignores them; `-f` is the load's.
    // The check commands' `noArgsRem` comes after `loadPackage`, which prints nothing.
    if cmd != "clean" && !inv.args.is_empty() {
        let _ = load_recorded_or_toml(inv, args, &cmd)?;
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            inv.args.join(" ")
        )));
    }
    let (ws, _, manifest_missing) = load_recorded_or_toml(inv, args, &cmd)?;
    let root = ws.root();
    let code = match cmd.as_str() {
        "check-build" => i32::from(root.config.default_targets.is_empty()),
        "check-test" => i32::from(root.config.test_driver.is_empty()),
        "check-lint" => {
            i32::from(root.config.lint_driver.is_empty() && root.config.builtin_lint != Some(true))
        }
        _ => {
            let pkgs: Vec<&super::workspace::Package> = if inv.args.is_empty() {
                ws.packages.iter().collect()
            } else {
                let mut out = Vec::new();
                for spec in &inv.args {
                    let name = super::config::legal_or_simple_name(spec);
                    match ws.packages.iter().find(|p| p.base_name == name) {
                        Some(p) => out.push(p),
                        None => {
                            // After `loadWorkspace`, which creates a missing manifest.
                            if manifest_missing {
                                let dir =
                                    PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
                                create_manifest(&dir, root)?;
                            }
                            return Err(Delegated::cli(format!("unknown package `{spec}`")));
                        }
                    }
                }
                out
            };
            // `lake clean`'s `loadWorkspace` creates a missing manifest, as Lake says (the check
            // commands load the root package alone: `loadPackage`).
            if manifest_missing {
                let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
                create_manifest(&dir, root)?;
            }
            for p in pkgs {
                let dir = p.build_dir();
                if let Err(e) = std::fs::remove_dir_all(&dir)
                    && e.kind() != std::io::ErrorKind::NotFound
                {
                    return Err(format!("clean: {}: {e}", dir.display()).into());
                }
            }
            0
        }
    };
    log_native(args);
    Ok(code)
}

/// `lake version-tags` and `lake reservoir-config` natively for a `lakefile.toml` root (spec 031
/// FR43, Lake/CLI/Main.lean `versionTags`, `reservoirConfig`): the package's Git tags (`git tag`)
/// that are version-like (a `v` and a digit: `defaultVersionTags`), one per line, or its
/// Reservoir configuration as pretty JSON (`ReservoirConfig`, schema 1.0.0: name, version, those
/// tags, description, homepage, keywords, `platformIndependent`, license, the license files that
/// exist (under the package's directory) and the README if it exists, `doIndex`). A configured `versionTags`, a schema version asked for and a
/// `lakefile.lean` root go to Lake.
fn lake_reservoir(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    let cmd = inv.command.clone().unwrap_or_default();
    inv.process_options()?;
    // `-K key[=value]` (the root's `lakeOpts`) and `-R` are the load's.
    let mut kopts: Vec<(String, String)> = Vec::new();
    let mut rest_opts = Vec::new();
    let mut other = std::mem::take(&mut inv.opts.other).into_iter();
    while let Some(o) = other.next() {
        match o.as_str() {
            "-R" | "--reconfigure" => {}
            "-K" => {
                let kv = other.next().unwrap_or_default();
                let (k, v) = kv.split_once('=').unwrap_or((kv.as_str(), ""));
                kopts.retain(|(k2, _)| k2 != k);
                kopts.push((k.to_string(), v.to_string()));
            }
            _ => rest_opts.push(o),
        }
    }
    if let Some(o) = foreign_option(&rest_opts, OptUse::Load) {
        return Err(format!("option {o}").into());
    }
    // `mkLoadConfig`'s workspace directory first; then `reservoir-config`'s schema version
    // (`StdVer.parse`, Lake's messages); then `noArgsRem`, before the load.
    let root_dir = inv.opts.root_dir.as_deref().unwrap_or(".");
    if std::fs::canonicalize(root_dir).is_err() {
        return Err(Delegated::cli(format!(
            "workspace directory not found: {root_dir}"
        )));
    }
    let extra = if cmd == "reservoir-config" {
        if let Some(v) = inv.args.first()
            && let Err(e) = super::toml::decode::parse_std_ver(v)
        {
            return Err(Delegated::cli(format!("invalid target version: {e}")));
        }
        inv.args.get(1..).unwrap_or_default()
    } else {
        &inv.args[..]
    };
    if !extra.is_empty() {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            extra.join(" ")
        )));
    }
    check_root_config(inv)?;
    // `loadPackage`: the root package alone; a `lakefile.lean` (or one `-f` names) through Lake's
    // loader in this process, which prints its log (spec 031 FR35).
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    let root = std::fs::canonicalize(&dir).map_err(|e| format!("{cmd}: {e}"))?;
    let lake = std::env::current_exe()
        .map_err(|e| format!("{cmd}: {e}"))?
        .with_file_name("lake");
    let default_toml = inv.opts.config_file.is_none()
        && !dir.join("lakefile.lean").exists()
        && dir.join("lakefile.toml").is_file();
    let decoded = if default_toml {
        super::config::load_config(&root.join("lakefile.toml"), &lake).ok()
    } else {
        None
    };
    let cfg = match decoded {
        Some(cfg) => cfg,
        None => {
            let Some(lean) = super::offer::loader() else {
                return Err(Delegated::in_lean());
            };
            let log = super::init::Logger::new(inv);
            let load = super::offer::RootLoad {
                dir: root.clone(),
                config_file: inv
                    .opts
                    .config_file
                    .clone()
                    .unwrap_or_else(|| "lakefile".to_string()),
                opts: kopts,
                out_lv: log.out_rank(),
                ansi: log.ansi_mode(),
            };
            let Ok((_, text)) = lean.config_string(&load, 1) else {
                log_native(args);
                return Ok(1);
            };
            super::config::parse_toml_config(&text).map_err(|e| format!("{cmd}: {}", e.0))?
        }
    };
    let cfg = &cfg;
    // `GitRepo.getTags`: `git tag`'s lines (none when Git fails).
    let tags: Vec<String> = std::process::Command::new("git")
        .args(["tag"])
        .current_dir(&root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| {
            String::from_utf8_lossy(&o.stdout)
                .trim()
                .split('\n')
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default();
    // `Package.versionTags` (Lake's default: `isVerLike`).
    let pattern = cfg
        .version_tags
        .clone()
        .unwrap_or(super::config::StrPat::VerLike);
    let version_tags: Vec<String> = tags.into_iter().filter(|t| pattern.matches(t)).collect();
    log_native(args);
    if cmd == "version-tags" {
        for t in &version_tags {
            println!("{t}");
        }
        return Ok(0);
    }
    let license_files: Vec<String> = cfg
        .license_files
        .clone()
        .unwrap_or_else(|| vec!["LICENSE".to_string()])
        .into_iter()
        // `Package.licenseFiles`: each under the package's directory, as Lake prints them.
        .map(|f| root.join(f))
        .filter(|f| f.exists())
        .map(|f| f.display().to_string())
        .collect();
    let readme = cfg
        .readme_file
        .clone()
        .unwrap_or_else(|| "README.md".to_string());
    let readme = root.join(&readme).exists().then_some(readme);
    let version = if cfg.version.is_empty() {
        "0.0.0".to_string()
    } else {
        cfg.version.clone()
    };
    let json = serde_json::json!({
        "name": cfg.orig_name.to_string(),
        "version": version,
        "versionTags": version_tags,
        "description": cfg.description,
        "homepage": cfg.homepage,
        "keywords": cfg.keywords,
        "platformIndependent": cfg.lean.platform_independent,
        "license": cfg.license,
        "licenseFiles": license_files,
        "readmeFile": readme,
        "doIndex": cfg.reservoir,
        "schemaVersion": "1.0.0",
    });
    println!("{}", super::lean_json::pretty(&json));
    Ok(0)
}

/// `lake script list|run|doc|help`, `lake scripts` and `lake run` natively for a workspace of
/// `lakefile.toml` packages (spec 031 FR32, Lake/CLI/Main.lean `script`), which declares no
/// scripts: nothing to list, no default script to run, and Lake's errors for a script named
/// ("unknown script", "invalid script specifier", "missing script name"); `script help` and a
/// subcommand's `--help` print Lake's help. A `lakefile.lean` package (whose scripts are Lean
/// code), a package name that is not the workspace's, extra arguments and an unknown subcommand
/// go to Lake.
fn lake_script(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    let sub = match inv.command.as_deref() {
        Some("scripts") => "list".to_string(),
        Some("run") => "run".to_string(),
        _ => {
            if inv.args.is_empty() {
                return Err(Delegated::cli("missing command"));
            }
            let sub = inv.args.remove(0);
            // `processLeadingOptions` between `lake script <cmd>` and its arguments.
            inv.process_leading_options()?;
            if inv.opts.wants_help {
                println!("{}", super::help::help_script(&sub));
                log_native(args);
                return Ok(0);
            }
            sub
        }
    };
    match sub.as_str() {
        "help" => {
            println!(
                "{}",
                super::help::help_script(inv.args.first().map_or("", |a| a.as_str()))
            );
            log_native(args);
            return Ok(0);
        }
        "list" | "doc" => inv.process_options()?,
        "run" => inv.process_leading_options()?,
        _ => return Err(Delegated::cli(format!("unknown command '{sub}'"))),
    }
    if let Some(o) = foreign_option(&inv.opts.other, OptUse::Load) {
        return Err(format!("option {o}").into());
    }
    if inv.opts.wants_help || inv.opts.json || inv.opts.config_file.is_some() {
        return Err("option -h/-J/-f".into());
    }
    // `script doc`'s `takeArg "script name"` comes before the workspace's load.
    if sub == "doc" && inv.args.is_empty() {
        eprintln!("error: missing script name");
        log_native(args);
        return Ok(1);
    }
    // `noArgsRem`, before the workspace is loaded.
    if sub == "list" && !inv.args.is_empty() {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            inv.args.join(" ")
        )));
    }
    if sub == "doc" && inv.args.len() > 1 {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            inv.args[1..].join(" ")
        )));
    }
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    check_root_config(inv)?;
    // A `lakefile.lean` package's scripts, and a load the options change, are the in-process
    // loader's (spec 031 FR54: `InProcess::script`, Lake's own `script` in this process).
    if needs_lake_loader(&dir) || inv.opts.config_file.is_some() || changes_load(inv) {
        return in_process(args, |lean| lean.script(args), &format!("script {sub}"));
    }
    let (ws, _, manifest_missing) = load_toml_workspace(&dir)?;
    // `parseScriptSpec`: a script of the workspace, or `<package>/<script>` (a package of the
    // workspace's, whose scripts there are none of either).
    let spec_error = |spec: &str| -> Result<String, Delegated> {
        match spec.split('/').collect::<Vec<_>>()[..] {
            [_] => Ok(format!("unknown script {spec}")),
            [pkg, _] => {
                let name = super::config::legal_or_simple_name(pkg);
                if ws.packages.iter().any(|p| p.base_name == name) {
                    Ok(format!("unknown script {spec}"))
                } else {
                    Ok(format!("unknown package `{pkg}`"))
                }
            }
            _ => Ok(format!("invalid script specifier '{spec}' (too many '/')")),
        }
    };
    let error = match inv.args.first() {
        Some(spec) => Some(spec_error(spec)?),
        None => None,
    };
    if manifest_missing {
        create_manifest(&dir, ws.root())?;
    }
    log_native(args);
    match error {
        Some(e) => {
            eprintln!("error: {e}");
            Ok(1)
        }
        None => Ok(0),
    }
}

/// Lake's printing of a CLI command's `LogIO` log (on standard error): on success, the entries at
/// or above the out level (`--log-level`, else `trace` with `-v`, `warning` with `-q`, else
/// `info`); on failure, every entry. The command's exit code (1 on failure).
fn print_cli_log(log: &[super::trace::LogEntry], ok: bool, inv: &Invocation) -> i32 {
    let min = inv.opts.log_level.unwrap_or(if inv.opts.verbose {
        0
    } else if inv.opts.quiet {
        2
    } else {
        1
    });
    let mut out = String::new();
    for e in log {
        if !ok || super::cli_args::level_rank(&e.level).unwrap_or(1) >= min {
            out.push_str(&format!("{}: {}\n", e.level, e.message));
        }
    }
    use std::io::Write;
    let _ = std::io::stderr().lock().write_all(out.as_bytes());
    i32::from(!ok)
}

/// `lake pack [<file>]`, `lake unpack [<file>]` and `lake upload <tag>` natively (spec 031 FR42,
/// Lake/CLI/Actions.lean `Package.pack`, `unpack`, `uploadRelease`): the root package's build
/// directory archived with `tar` into the file (by default `.lake/<buildArchive>`), unpacked from
/// it, or packed and uploaded to the release with `gh release upload <tag> <archive> --clobber`
/// (`-R <releaseRepo>` when configured), with Lake's log. macOS (where Lake's `tar` leaves out
/// `._` files) and a missing argument go to Lake.
fn lake_pack(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    let cmd = inv.command.clone().unwrap_or_default();
    inv.process_options()?;
    if let Some(o) = foreign_option(&inv.opts.other, OptUse::Load) {
        return Err(format!("option {o}").into());
    }
    // A later `-h` and `-J` are ignored, as Lake ignores them; `-f` is the load's.
    if cfg!(target_os = "macos") {
        return Err(format!("{cmd}: macOS").into());
    }
    // `takeArg "release tag"` / `takeArg?`, then `noArgsRem`, before the workspace is loaded.
    if cmd == "upload" && inv.args.is_empty() {
        return Err(Delegated::cli("missing release tag"));
    }
    if inv.args.len() > 1 {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            inv.args[1..].join(" ")
        )));
    }
    let (ws, toolchain, manifest_missing) = load_recorded_or_toml(inv, args, &cmd)?;
    let root = ws.root();
    let archive = super::build_cache::build_archive(root, &toolchain.target);
    let default_file = root.dir.join(".lake").join(&archive);
    let file = match (cmd.as_str(), inv.args.first()) {
        ("upload", _) | (_, None) => default_file.clone(),
        (_, Some(f)) => PathBuf::from(f),
    };
    if manifest_missing {
        let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
        create_manifest(&dir, root)?;
    }
    log_native(args);
    let build_dir = path_str(&root.build_dir());
    let info = |m: String| super::trace::LogEntry {
        level: "info".into(),
        message: m,
    };
    let tar = std::path::Path::new("tar");
    let mut log = Vec::new();
    // `Package.pack` (`tar`: the file's parent created, the directory's contents archived).
    let pack = |file: &std::path::Path, log: &mut Vec<super::trace::LogEntry>| -> bool {
        log.push(info(format!("packing {}", file.display())));
        if let Some(d) = file.parent().filter(|d| !d.as_os_str().is_empty()) {
            let _ = std::fs::create_dir_all(d);
        }
        let a = ["-cvv", "-z", "-f", &path_str(file), "-C", &build_dir, "."].map(String::from);
        let (l, ok) = super::exe::run_proc_quiet(tar, &a);
        log.extend(l);
        ok
    };
    let ok = match cmd.as_str() {
        "pack" => pack(&file, &mut log),
        "unpack" => {
            log.push(info(format!("unpacking {}", file.display())));
            let _ = std::fs::create_dir_all(&build_dir);
            let a = ["-xvvz", "-f", &path_str(&file), "-C", &build_dir].map(String::from);
            let (l, ok) = super::exe::run_proc_quiet(tar, &a);
            log.extend(l);
            ok
        }
        _ => {
            let tag = inv.args[0].clone();
            pack(&default_file, &mut log) && {
                log.push(info(format!("uploading {tag}:{archive}")));
                let mut a: Vec<String> = [
                    "release",
                    "upload",
                    &tag,
                    &path_str(&default_file),
                    "--clobber",
                ]
                .map(String::from)
                .to_vec();
                if let Some(repo) = &root.config.release_repo {
                    a.extend(["-R".to_string(), repo.clone()]);
                }
                let (l, ok) = super::exe::run_proc(std::path::Path::new("gh"), &a);
                log.extend(l);
                ok
            }
        }
    };
    Ok(print_cli_log(&log, ok, inv))
}

/// Lake's `subArgs`: what follows `--`, which the command line's leading options may have read
/// already (`lake test -- a b`), else among the command's arguments (`lake test -v -- a b`); the
/// arguments before it stay the command's.
fn take_sub_args(inv: &mut Invocation) -> Vec<String> {
    let (before, sub_args) = if let Some(i) = inv.opts.other.iter().position(|o| o == "--") {
        inv.opts.other.remove(i);
        (Vec::new(), std::mem::take(&mut inv.args))
    } else {
        match inv.args.iter().position(|a| a == "--") {
            Some(i) => (inv.args[..i].to_vec(), inv.args[i + 1..].to_vec()),
            None => (inv.args.clone(), Vec::new()),
        }
    };
    inv.args = before;
    sub_args
}

/// `lake serve [-- args]` natively (spec 031 FR36, Lake/CLI/Serve.lean `serve`): the workspace
/// loaded (a `lakefile.toml` workspace, or a `lakefile.lean` one whose load a build recorded),
/// then the toolchain's `lean --server` run with its augmented environment
/// (`Workspace.augmentedEnvVars`, what `lake env` prints), the root package's
/// `moreGlobalServerArgs` and the arguments after `--`: its exit code. A workspace Lake would
/// fail to load (it then falls back to plain `lean --server`, warning), or load with its own
/// messages, goes to Lake.
fn lake_serve(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    let sub_args = take_sub_args(inv);
    inv.process_options()?;
    if let Some(o) = foreign_option(&inv.opts.other, OptUse::Env) {
        return Err(format!("option {o}").into());
    }
    // A later `-h` and `-J` are ignored, as Lake ignores them; `-f` is the load's.
    // `noArgsRem`, before the workspace is loaded.
    if !inv.args.is_empty() {
        return Err(Delegated::cli(format!(
            "unexpected arguments: {}",
            inv.args.join(" ")
        )));
    }
    let exe = std::env::current_exe().map_err(|e| format!("serve: {e}"))?;
    let lean = exe
        .with_file_name(if cfg!(windows) { "lean.exe" } else { "lean" })
        .to_string_lossy()
        .into_owned();
    // `serve`: a workspace that fails to load (its log replayed) falls back to a plain server
    // with `Env.baseVars` and `LAKE_INVALID_CONFIG` (Lake/CLI/Serve.lean).
    if let Err(d) = check_root_config(inv) {
        let Some(msg) = d.error else {
            return Err(d);
        };
        let line = format!("error: {msg}");
        eprintln!("{line}");
        eprintln!(
            "warning: package configuration has errors, falling back to plain `lean --server`"
        );
        let mut vars = augmented_env(None).map_err(|e| e.delegated("serve: environment"))?;
        vars.truncate(16);
        vars.push(("LAKE_INVALID_CONFIG", Some(format!("{line}\n"))));
        let mut server_args = vec!["--server".to_string()];
        server_args.extend(sub_args);
        log_native(args);
        return Ok(spawn_with_env(&lean, &server_args, &vars));
    }
    let loaded = match load_recorded_or_toml(inv, args, "serve") {
        // The loader printed the load's errors: Lake's fallback to a plain server follows. (Its
        // `LAKE_INVALID_CONFIG` holds the whole log; the loader printed it, so here it holds
        // the load's last error, which `setup-file` reports to the editor.)
        Err(Delegated { ran: Some(_), .. }) => {
            eprintln!(
                "warning: package configuration has errors, falling back to plain `lean --server`"
            );
            let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
            let rel = inv.opts.config_file.as_deref().unwrap_or("lakefile");
            let file = std::fs::canonicalize(&dir).unwrap_or(dir).join(rel);
            let file = if std::path::Path::new(rel).extension().is_some() {
                file
            } else if file.with_extension("lean").exists() {
                file.with_extension("lean")
            } else {
                file.with_extension("toml")
            };
            let mut vars = augmented_env(None).map_err(|e| e.delegated("serve: environment"))?;
            vars.truncate(16);
            vars.push((
                "LAKE_INVALID_CONFIG",
                Some(format!(
                    "error: {}: package configuration has errors\n",
                    file.display()
                )),
            ));
            let mut server_args = vec!["--server".to_string()];
            server_args.extend(sub_args);
            log_native(args);
            return Ok(spawn_with_env(&lean, &server_args, &vars));
        }
        r => r?,
    };
    let (ws, _, manifest_missing) = loaded;
    let vars = augmented_env(Some(&ws)).map_err(|e| e.delegated("serve: environment"))?;
    // `loadWorkspace`: a missing manifest created, as Lake says.
    if manifest_missing {
        let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
        create_manifest(&dir, ws.root())?;
    }
    let mut server_args = vec!["--server".to_string()];
    server_args.extend(ws.root().config.more_global_server_args.iter().cloned());
    server_args.extend(sub_args);
    log_native(args);
    Ok(spawn_with_env(&lean, &server_args, &vars))
}

/// `lake test` and `lake lint` (Lake/CLI/Main.lean, `Package.test`/`Package.lint` in
/// Lake/CLI/Actions.lean): the root package's driver (`pkg/driver` or `driver`,
/// `Package.resolveDriver`) run natively when it is an executable (built as `lake exe` builds it,
/// then run with the driver's configured arguments and those after `--`) or, for `test`, a library
/// (built as `lake build` builds it, Lake's output on standard output, no summary when it
/// succeeds). Anything else goes to Lake, which reports it: no driver, a script (a
/// `lakefile.lean` package's), arguments before `--`, `lint`'s builtin linting.
fn lake_test(inv: &mut Invocation, args: &[String], lint: bool) -> Result<i32, Delegated> {
    let what = if lint { "lint" } else { "test" };
    let sub_args = take_sub_args(inv);
    inv.process_options()?;
    if let Some(o) = foreign_option(&inv.opts.other, OptUse::Build) {
        return Err(format!("option {o}").into());
    }
    // A later `-h` and `-J` are ignored, as Lake ignores them; `-f` is the load's.
    // spec 031 FR54: builtin linting (`runBuiltinLint`, then the driver) is Lake's own `lint` in
    // this process (`InProcess::lint`), whether the command line asks for it or the package does.
    let builtin_flag = inv.opts.other.iter().any(|o| {
        matches!(
            o.as_str(),
            "--builtin-lint"
                | "--builtin-only"
                | "--record-exceptions"
                | "--code-quality"
                | "--linters"
                | "--lint-only"
                | "--checks"
        )
    });
    if lint && builtin_flag {
        return in_process(args, |lean| lean.lint(args), "lint");
    }
    let loaded = load_recorded_or_toml(inv, args, what)?;
    // spec 031 FR45: Lake's errors after `loadWorkspace` (a missing manifest created first, as it
    // says).
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    let after_load = |root: &super::workspace::Package, msg: String| -> Delegated {
        if loaded.2
            && let Err(d) = create_manifest(&dir, root)
        {
            return d.into();
        }
        Delegated::cli(msg)
    };
    let root = loaded.0.root();
    let pretty = super::workspace::display_unescaped(&root.base_name);
    let (driver, cfg_args) = if lint {
        if root.config.builtin_lint == Some(true) {
            return in_process(args, |lean| lean.lint(args), "lint");
        }
        if root.config.lint_driver.is_empty() {
            return Err(after_load(
                root,
                "no lint driver configured and builtin linting is disabled".into(),
            ));
        }
        (
            root.config.lint_driver.clone(),
            root.config.lint_driver_args.clone(),
        )
    } else {
        (
            root.config.test_driver.clone(),
            root.config.test_driver_args.clone(),
        )
    };
    // `noArgsRem`, after the load.
    if !inv.args.is_empty() {
        return Err(after_load(
            root,
            format!("unexpected arguments: {}", inv.args.join(" ")),
        ));
    }
    // `Package.resolveDriver`.
    let (pkg_name, driver) = match driver.split('/').collect::<Vec<_>>()[..] {
        [""] => {
            return Err(after_load(
                root,
                format!("{pretty}: no {what} driver configured"),
            ));
        }
        [p, d] => (p.to_string(), d.to_string()),
        [d] => (root.base_name.to_string(), d.to_string()),
        _ => {
            return Err(after_load(
                root,
                format!("{pretty}: invalid {what} driver '{driver}' (too many '/')"),
            ));
        }
    };
    let Some(pkg) = loaded
        .0
        .packages
        .iter()
        .find(|p| p.base_name == super::config::legal_or_simple_name(&pkg_name))
    else {
        return Err(after_load(
            root,
            format!("{pretty}: unknown {what} driver package '{pkg_name}'"),
        ));
    };
    let spec = format!("{pkg_name}/{driver}");
    // A script comes first (`pkg.scripts.find?`; only a `lakefile.lean` package has scripts, which
    // Lake's description lists): Lake's own `script run` in this process (spec 031 FR54), with the
    // driver's configured arguments and those after `--`.
    if pkg.config.scripts.contains(&driver) {
        let mut line = load_option_args(inv);
        line.extend(["script".to_string(), "run".to_string(), spec.clone()]);
        line.extend(cfg_args);
        line.extend(sub_args);
        return in_process(args, |lean| lean.script(&line), what);
    }
    if pkg
        .config
        .lean_exes
        .iter()
        .any(|e| e.name.to_string() == driver)
    {
        let mut exe_args = cfg_args;
        exe_args.extend(sub_args);
        return run_exe_target(inv, args, &spec, &exe_args, loaded);
    }
    let is_lib = pkg
        .config
        .lean_libs
        .iter()
        .any(|l| l.name.to_string() == driver);
    let pkg_pretty = super::workspace::display_unescaped(&pkg.base_name);
    if !is_lib {
        let msg = if lint {
            format!("{pkg_pretty}: invalid lint driver: unknown script or executable '{driver}'")
        } else {
            format!(
                "{pkg_pretty}: invalid test driver: unknown script, executable, or library '{driver}'"
            )
        };
        return Err(after_load(root, msg));
    }
    if lint {
        return Err(after_load(
            root,
            format!("{pkg_pretty}: invalid lint driver: unknown script or executable '{driver}'"),
        ));
    }
    if !cfg_args.is_empty() || !sub_args.is_empty() {
        return Err(after_load(
            root,
            format!("{pkg_pretty}: arguments cannot be passed to a library test driver"),
        ));
    }
    let (ws, toolchain, manifest_missing) = loaded;
    if !inv.opts.no_build {
        super::cdn::fill_workspace(&ws, &toolchain);
    }
    let mut plan = Plan::new_with(ws, toolchain, &[spec], fetch_opts(inv).as_ref())
        .map_err(|e| format!("plan: {e}"))?;
    artifact_cache_unconsulted(&mut plan)?;
    old_mode_unmodeled(&plan, &inv.opts.other)?;
    lake_dynlibs_fresh(&plan)?;
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    if manifest_missing {
        create_manifest(&dir, plan.ws.root())?;
    }
    log_native(args);
    Ok(run_build_mode(&plan, inv, BuildMode::TestLib))
}

/// The toolchain of slean's `lake`: the Lean installed next to it (Lake's co-located install),
/// unless `LEAN_SYSROOT` names one.
fn lake_toolchain(dir: &std::path::Path) -> Result<Toolchain, String> {
    // `findInstall?` with `LAKE_OVERRIDE_LEAN` (spec 031 FR26): Lean's installation is
    // `LEAN_SYSROOT`'s (else `LEAN`'s or `PATH`'s `lean --print-prefix`), Lake's stays this one.
    // (A `lean` that does not answer as Lean's leaves its version unknown: no native build.)
    if env_var("LAKE_OVERRIDE_LEAN")
        .as_deref()
        .and_then(env_to_bool)
        .unwrap_or(false)
        && let Some(own) = std::env::current_exe()
            .ok()
            .and_then(|e| Some(e.parent()?.parent()?.to_path_buf()))
    {
        let lean_sys = match env_var("LEAN_SYSROOT") {
            Some(s) => PathBuf::from(s),
            None => {
                let lean = env_var("LEAN").unwrap_or_else(|| "lean".into());
                let out = std::process::Command::new(&lean)
                    .arg("--print-prefix")
                    .output()
                    .ok()
                    .filter(|o| o.status.success())
                    .ok_or_else(|| "toolchain: LAKE_OVERRIDE_LEAN without Lean".to_string())?;
                PathBuf::from(String::from_utf8_lossy(&out.stdout).trim())
            }
        };
        let mut t = toolchain_at(lean_sys.clone()).unwrap_or_else(|_| Toolchain {
            lean: lean_sys.join("bin").join("lean"),
            lake: own.join("bin").join("lake"),
            sysroot: lean_sys,
            version: String::new(),
            githash: String::new(),
            target: String::new(),
        });
        t.lake = own.join("bin").join("lake");
        return Ok(t);
    }
    match lake_sysroot() {
        Some(sysroot) => toolchain_at(sysroot).map_err(|e| format!("toolchain: {e}")),
        None => Toolchain::detect(dir).map_err(|e| format!("toolchain: {e}")),
    }
}

/// The sysroot of [`lake_toolchain`]: `LEAN_SYSROOT`, else the directory above this executable's.
fn lake_sysroot() -> Option<PathBuf> {
    // (With `LAKE_OVERRIDE_LEAN`, `LEAN_SYSROOT` names Lean's installation, not Lake's: Lake's
    // loader stays this one's, spec 031 FR26.)
    let overridden = env_var("LAKE_OVERRIDE_LEAN")
        .as_deref()
        .and_then(env_to_bool)
        .unwrap_or(false);
    if !overridden && let Some(s) = std::env::var_os("LEAN_SYSROOT") {
        return Some(PathBuf::from(s));
    }
    std::env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().and_then(|b| b.parent()).map(PathBuf::from))
}

/// The stamp of a file: size, modification time and inode.
type Stamp = (u64, i64, i64, u64);

/// The last toolchain [`toolchain_at`] found, with its sysroot and the stamp of its `lean`.
static TOOLCHAIN: std::sync::Mutex<Option<(PathBuf, Stamp, Toolchain)>> =
    std::sync::Mutex::new(None);

/// [`Toolchain::at_sysroot`], remembered while the sysroot's `lean` keeps its stamp: `lean
/// --version` (most of a no-op's time) runs once per process.
fn toolchain_at(sysroot: PathBuf) -> Result<Toolchain, String> {
    let lean_name = if cfg!(windows) { "lean.exe" } else { "lean" };
    let stamp = std::fs::metadata(sysroot.join("bin").join(lean_name))
        .ok()
        .map(|m| {
            let id = slean_olean::archive::FileId::of_metadata(&m);
            (id.size, id.mtime, id.mtime_ns as i64, id.ino)
        });
    let mut memo = TOOLCHAIN.lock().unwrap_or_else(|e| e.into_inner());
    if let (Some(s), Some((root, st, tc))) = (stamp, memo.as_ref())
        && *root == sysroot
        && *st == s
    {
        return Ok(tc.clone());
    }
    let tc = Toolchain::at_sysroot(sysroot.clone())?;
    if let Some(s) = stamp {
        *memo = Some((sysroot, s, tc.clone()));
    }
    Ok(tc)
}

/// Whether Lake's artifact cache can change what this build does: written by it for every package
/// (`LAKE_ARTIFACT_CACHE` true), or holding artifacts Lake would restore instead of building (it
/// reads the cache by default, `Package.isArtifactCacheReadable`). What Lake writes for a
/// dependency of its own `enableArtifactCache` a native build does not write (DIFFERENCES.md: its
/// modules are `.slean` files, kept by slean's own caches). The cache is Lake's
/// `lakeCache`: `LAKE_CACHE_DIR` (empty: the workspace's `.lake/cache`), else the toolchain's
/// directory under elan, else the system cache's `lake`, else the workspace's.
fn artifact_cache_use(root: &std::path::Path, scopes: Option<&[String]>) -> CacheUse {
    artifact_cache_use_with(root, scopes, &env_var)
}

/// What Lake's artifact cache means for a build (spec 031 FR15).
#[derive(Debug, PartialEq)]
enum CacheUse {
    /// Nothing Lake would restore, and nothing Lake writes.
    None,
    /// Lake writes the cache for every package (`LAKE_ARTIFACT_CACHE`), or, without the
    /// workspace's scopes, the cache holds artifacts: the build is Lake's.
    Lake,
    /// Mappings under these of the workspace's scopes (their indexes), which Lake reads for the
    /// jobs it would run in those packages.
    Scopes(Vec<usize>),
}

/// The cache scopes of `ws`'s packages (`Package.cacheScope`: each one's name, unescaped), under
/// which Lake's cache holds a package's input-to-output mappings.
fn cache_scopes(ws: &Workspace) -> Vec<String> {
    ws.packages
        .iter()
        .map(|p| super::workspace::display_unescaped(&p.base_name))
        .collect()
}

/// [`artifact_cache_use`] with `env` as the environment. With the workspace's `scopes`, only
/// mappings under them count: Lake looks up a stale artifact's input hash under its package's scope
/// alone (`Cache.outputsFile scope inputHash`, `getArtifacts?`), so another project's entries
/// (a package with `enableArtifactCache` built on the same machine) restore nothing here; without
/// them, any artifact does.
fn artifact_cache_use_with(
    root: &std::path::Path,
    scopes: Option<&[String]>,
    env_var: &dyn Fn(&str) -> Option<String>,
) -> CacheUse {
    let mut dirs: Vec<PathBuf> = vec![root.join(".lake").join("cache")];
    match env_var("LAKE_CACHE_DIR") {
        Some(d) if !d.is_empty() => dirs.push(PathBuf::from(d)),
        Some(_) => {}
        None => {
            let home = env_var("HOME").map(PathBuf::from);
            let elan = env_var("ELAN_HOME")
                .map(PathBuf::from)
                .or_else(|| home.as_ref().map(|h| h.join(".elan")));
            let toolchain = env_var("ELAN_TOOLCHAIN").unwrap_or_else(lean_toolchain);
            if let Some(e) = elan {
                // `ElanInstall.toolchainDir`: the name with `/` as `--` and `:` as `---`.
                let dir = toolchain.replace('/', "--").replace(':', "---");
                dirs.push(e.join("toolchains").join(dir).join("lake").join("cache"));
            }
            let cache_home = env_var("XDG_CACHE_HOME")
                .map(PathBuf::from)
                .or_else(|| home.map(|h| h.join(".cache")));
            if let Some(c) = cache_home {
                dirs.push(c.join("lake"));
            }
        }
    }
    let non_empty =
        |d: PathBuf| std::fs::read_dir(d).is_ok_and(|mut entries| entries.next().is_some());
    match scopes {
        Some(scopes) => {
            let used: Vec<usize> = (0..scopes.len())
                .filter(|&i| {
                    dirs.iter()
                        .any(|d| non_empty(d.join("outputs").join(&scopes[i])))
                })
                .collect();
            if used.is_empty() {
                CacheUse::None
            } else {
                CacheUse::Scopes(used)
            }
        }
        None if dirs.iter().any(|d| non_empty(d.join("artifacts"))) => CacheUse::Lake,
        None => CacheUse::None,
    }
}

/// spec 031 FR15: the workspace `ws` goes to Lake when Lake's artifact cache holds mappings under
/// any of its packages' scopes (a command that plans no dry run: `setup-file`).
fn artifact_cache_unused(ws: &Workspace) -> Result<(), String> {
    // (A package that writes the cache: `setup-file`'s native build saves nothing, spec 031 FR47.)
    if artifact_cache_writes(ws).is_some_and(|ac| ac.pkgs.iter().any(|p| p.writable)) {
        return Err("artifact cache: a package writes it".into());
    }
    match artifact_cache_use(&ws.root_dir, Some(&cache_scopes(ws))) {
        CacheUse::None => Ok(()),
        _ => Err("artifact cache".into()),
    }
}

/// spec 031 FR15: Lake consults its artifact cache only for a job it runs (`getArtifacts?`, after
/// the saved trace's check), so mappings under a package's scope send the build to Lake only when
/// one of that package's modules is out of date, which a silent dry run of `plan` tells (the CDN
/// has filled the dependencies by then), or, for the root package's mappings, when any other job
/// of the plan is: on a machine where some project wrote Mathlib's mappings, a workspace whose
/// Mathlib is built stays native.
/// spec 031 FR49: `--old` is modeled for modules; native code's jobs (object files, libraries,
/// executables) check their modification times too, which slean's build does not yet: a plan
/// with them goes to Lake under `--old` (`other`: the command's options).
fn old_mode_unmodeled(plan: &Plan, other: &[String]) -> Result<(), String> {
    if other.iter().any(|o| o == "--old")
        && (!plan.exes.is_empty() || !plan.statics.is_empty() || !plan.cos.is_empty())
    {
        return Err("--old with native code".into());
    }
    Ok(())
}

fn artifact_cache_unconsulted(plan: &mut Plan) -> Result<(), String> {
    // spec 031 FR47: the build saves the outputs of the packages that write the cache, and
    // restores an out-of-date module of one that reads it from the outputs the cache holds.
    plan.art_cache = artifact_cache_writes(&plan.ws);
    let Some(ac) = &plan.art_cache else {
        return Ok(());
    };
    // Lake saves its native code too (object files, libraries, executables), which slean's build
    // does not yet: a plan building them for a package that writes the cache is Lake's.
    for (pi, pc) in ac.pkgs.iter().enumerate() {
        let native_code = plan.exes.iter().any(|e| e.pkg == pi)
            || plan.statics.iter().any(|s| s.pkg == pi)
            || plan.cos.iter().any(|&m| plan.modules[m].pkg == pi);
        if pc.writable && native_code {
            return Err(format!(
                "artifact cache: {} saves its native code",
                pc.scope
            ));
        }
    }
    Ok(())
}

/// spec 031 FR47: Lake's artifact cache as `ws`'s build uses it (`Workspace.lakeCache`): each
/// package writes it when `Package.isArtifactCacheWritable` (its own `enableArtifactCache`, else
/// the workspace's: `LAKE_ARTIFACT_CACHE`, else the root's; off by default) and reads it when
/// `Package.isArtifactCacheReadable` (the same, on by default).
fn artifact_cache_writes(ws: &Workspace) -> Option<super::build::ArtCache> {
    let ws_default = env_var("LAKE_ARTIFACT_CACHE")
        .as_deref()
        .and_then(env_to_bool)
        .or(ws.root().config.enable_artifact_cache);
    // `Package.restoreAllArtifacts`: its own, else `LAKE_RESTORE_ARTIFACTS`, else the root's.
    let restore_default = env_var("LAKE_RESTORE_ARTIFACTS")
        .as_deref()
        .and_then(env_to_bool)
        .or(ws.root().config.restore_all_artifacts);
    let pkgs = ws
        .packages
        .iter()
        .map(|p| {
            let set = p.config.enable_artifact_cache.or(ws_default);
            super::build::PkgCache {
                scope: super::workspace::display_unescaped(&p.base_name),
                writable: set.unwrap_or(false),
                readable: set.unwrap_or(true),
                restore_all: p
                    .config
                    .restore_all_artifacts
                    .or(restore_default)
                    .unwrap_or(false),
            }
        })
        .collect();
    Some(super::build::ArtCache {
        dir: ws_lake_cache(ws),
        pkgs,
    })
}

/// A build that builds nothing and prints nothing: which modules and jobs a build would build
/// (its report's failures).
fn silent_dry_run() -> BuildOptions {
    BuildOptions {
        old: false,
        jobs: lake_jobs(&env_var),
        rehash: false,
        no_build: false,
        verbose: false,
        quiet: true,
        dry_run: true,
        silent: true,
        lake_output: false,
        lake_stderr: false,
        ansi: false,
        fail_lv: 3,
        out_lv: None,
        runner: None,
    }
}

/// spec 015 FR21, spec 031 FR18: a plan whose traces mix in shared libraries Lake built
/// (`Plan::lake_dynlib_libs`) stays native only while none of those libraries' modules needs
/// building (a silent dry run): Lake would link the library again, and its importers' traces
/// would mix in the new library's hash, which a native build cannot know.
fn lake_dynlibs_fresh(plan: &Plan) -> Result<(), String> {
    if plan.lake_dynlib_libs.is_empty() {
        return Ok(());
    }
    let report = plan.build(&silent_dry_run());
    let stale = report.failed.iter().find(|n| {
        plan.by_name.get(*n).is_some_and(|&i| {
            let m = &plan.modules[i];
            plan.lake_dynlib_libs.contains(&(m.pkg, m.lib))
        })
    });
    match stale {
        Some(n) => Err(format!(
            "{n}: a module of a library whose shared libraries Lake built needs building"
        )),
        None => Ok(()),
    }
}

/// Loads the workspace at `dir` when every package is configured by `lakefile.toml`: the
/// workspace, its toolchain, and whether the manifest is missing (to create, as Lake does).
fn load_toml_workspace(dir: &std::path::Path) -> Result<(Workspace, Toolchain, bool), Delegated> {
    load_toml_workspace_as(dir, None)
}

/// [`load_toml_workspace`] with the root's configuration `-f` names (a `.toml` file).
fn load_toml_workspace_as(
    dir: &std::path::Path,
    root_config: Option<&str>,
) -> Result<(Workspace, Toolchain, bool), Delegated> {
    if root_config.is_none()
        && (dir.join("lakefile.lean").exists() || !dir.join("lakefile.toml").is_file())
    {
        return Err("lakefile.lean".into());
    }
    let manifest_missing = !dir.join("lake-manifest.json").is_file();
    // Every package must be configured by `lakefile.toml`: checked from the manifest before
    // loading, since loading a `lakefile.lean` would elaborate it (and write its `.olean`).
    if !manifest_missing && !all_packages_toml(dir) {
        return Err("dependency lakefile.lean".into());
    }
    let toolchain = lake_toolchain(dir)?;
    let ws = Workspace::load_rooted(dir, root_config.map(std::path::Path::new), &toolchain.lake)
        .map_err(|e| format!("workspace: {e}"))?;
    if ws
        .packages
        .iter()
        .any(|p| p.config_file.extension().and_then(|e| e.to_str()) != Some("toml"))
    {
        return Err("dependency lakefile.lean".into());
    }
    Ok((ws, toolchain, manifest_missing))
}

/// A `Lean.ModuleHeader` as its derived `FromJson` reads it, every field present; `None` for
/// anything else (Lake then reports its own error).
fn header_json(s: &str) -> Option<super::header::Header> {
    let v: serde_json::Value = serde_json::from_str(s).ok()?;
    let o = v.as_object()?;
    let imports = o
        .get("imports")?
        .as_array()?
        .iter()
        .map(|i| {
            let i = i.as_object()?;
            let module = i.get("module")?.as_str()?;
            // Escaped components (`«a.b»`) and the anonymous name read differently.
            if module.is_empty() || module.contains(['«', '»']) || module.starts_with('[') {
                return None;
            }
            Some(super::header::Import {
                module: super::hash::Name::from_dotted(module),
                import_all: i.get("importAll")?.as_bool()?,
                is_exported: i.get("isExported")?.as_bool()?,
                is_meta: i.get("isMeta")?.as_bool()?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(super::header::Header {
        imports,
        is_module: o.get("isModule")?.as_bool()?,
    })
}

/// `lake setup-file <file> [header]` (`Lake.CLI.Serve.setupFile`), which the Lean server runs
/// for each file it opens: builds the file's imports, reporting jobs on stderr (Lake's
/// `mkBuildConfig` default), and prints the file's `ModuleSetup` as compressed JSON on stdout.
/// The header is the file's own, or JSON given as the second argument, or a line on stdin for
/// `-`. Once that line is read, a delegated invocation passes it as the argument instead, which
/// Lake reads the same way.
/// The first of a build's options (`Options::other`) the native path does not handle. `-K` and
/// `-R`/`--reconfigure` are handled: they change only how a `lakefile.lean` is elaborated (its
/// `get_config?`, its `.olean`), which Lake's loader does with the same arguments
/// (FR14); a `lakefile.toml` reads neither.
/// What a command does with the options [`Invocation`] leaves in `other`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OptUse {
    /// It loads the workspace and nothing more.
    Load,
    /// It also gives Lake's environment (`LAKE_NO_CACHE` follows `--no-cache`/`--try-cache`).
    Env,
    /// It also builds.
    Build,
}

/// The first option the native path does not model for a command of kind `use_`, which goes to
/// Lake: the load's (`-K`, `-R`, `--update`/`-U`, `--packages`, `--keep-toolchain`) go through
/// Lake's loader ([`load_recorded_or_toml`]); `--no-cache`/`--try-cache` are Lake's `noCache`
/// ([`lake_no_cache`]); `--fail-fast`, `--offline` and `-o` change a build (`--old` is modeled,
/// spec 031 FR49). Lake ignores every other option for these commands.
fn foreign_option(other: &[String], use_: OptUse) -> Option<&str> {
    note_no_cache(other);
    let mut rest = other.iter();
    while let Some(o) = rest.next() {
        match o.as_str() {
            "--fail-fast" | "--offline" | "-o" if use_ == OptUse::Build => {
                return Some(o);
            }
            o if super::cli_args::takes_arg(o) => {
                rest.next();
            }
            _ => {}
        }
    }
    None
}

fn unhandled_option(other: &[String]) -> Option<&str> {
    let mut rest = other.iter();
    while let Some(o) = rest.next() {
        match o.as_str() {
            // (`--old`: spec 031 FR49.)
            "-R" | "--reconfigure" | "--old" => {}
            "-K" => {
                rest.next()?;
            }
            o => return Some(o),
        }
    }
    None
}

fn setup_file(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    inv.process_options()?;
    if !inv.opts.other.is_empty() {
        return Err(format!("option {}", inv.opts.other[0]).into());
    }
    if inv.opts.wants_help {
        return Err("option -h".into());
    }
    // spec 031 FR58: `-f`'s configuration (with an extension Lake supports); `-J` is `query`'s.
    if let Some(f) = inv.opts.config_file.as_deref()
        && !matches!(
            std::path::Path::new(f).extension().and_then(|e| e.to_str()),
            None | Some("lean" | "toml")
        )
    {
        return Err("option -f".into());
    }
    // (spec 031 FR82: verbosely, every job and the setup job's `file identified as module`; a
    // terminal gets ANSI progress.)
    {
        use std::io::IsTerminal;
        if std::io::stderr().is_terminal() {
            return Err("terminal".into());
        }
    }
    let (file, header_arg) = match inv.args.as_slice() {
        [f] => (f.clone(), None),
        [f, h] => (f.clone(), Some(h.clone())),
        _ => return Err("arguments".into()),
    };
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // A `lakefile.lean` workspace is set up inside Lean's `main` (its loader): go there before a
    // header is read from standard input, which a rerun could not read again.
    let toml_root = toml_root_config(inv, &dir);
    if toml_root.is_none() && super::offer::loader().is_none() {
        return Err(Delegated::in_lean());
    }
    let mut relayed: Option<Vec<String>> = None;
    let header = match header_arg.as_deref() {
        None => None,
        Some("-") => {
            // `IO.getStdin >>= (·.getLine)`: one line, with its newline.
            let mut line = String::new();
            if std::io::stdin().read_line(&mut line).is_err() {
                return Err("stdin".into());
            }
            let mut a = args.to_vec();
            if let Some(p) = a.iter().rposition(|x| x == "-") {
                a[p] = line.clone();
            }
            relayed = Some(a);
            match header_json(&line) {
                Some(h) => Some(h),
                None => {
                    return Err(Delegated {
                        why: "header JSON".into(),
                        args: relayed,
                        in_lean: false,
                        error: None,
                        ran: None,
                    });
                }
            }
        }
        Some(h) => Some(header_json(h).ok_or("header JSON")?),
    };
    let relay = |why: String| Delegated {
        why,
        args: relayed.clone(),
        in_lean: false,
        error: None,
        ran: None,
    };
    if toml_root.is_none() {
        // spec 031 FR55: `setupFile`'s answers before any load (`realConfigFile`: the
        // configuration itself, `LAKE_INVALID_CONFIG`), once the header is read as Lake reads it;
        // then Lake's loader, given the header line read from standard input (its relay).
        if let Some(code) = setup_file_answer(&dir, inv.opts.config_file.as_deref(), &file, args)? {
            return Ok(code);
        }
        let through = relayed.clone().unwrap_or_else(|| args.to_vec());
        return setup_file_through_lake(inv, &through, &file).map_err(|d| {
            if d.error.is_some() || d.ran.is_some() || d.in_lean {
                d
            } else {
                relay(d.why)
            }
        });
    }
    run_setup_file(
        &dir,
        toml_root.flatten().as_deref(),
        &file,
        header,
        inv,
        args,
    )
    .map_err(|d| {
        if d.error.is_some() || d.ran.is_some() {
            d
        } else {
            relay(d.why)
        }
    })
}

/// spec 031 FR55: `setupFile`'s answers before any load (Lake/CLI/Serve.lean): without a
/// configuration file (`realConfigFile`: `lakefile.lean`, else `lakefile.toml`), exit 2 silently
/// (`noConfigFileCode`); for the configuration file itself, its setup (the module `lakefile`,
/// Lake's shared library its plugin: `LakeInstall.ofLean`, Lake being co-located with Lean);
/// under `LAKE_INVALID_CONFIG`, that log and Lake's message, exit 1. `None`: the workspace is
/// loaded.
fn setup_file_answer(
    dir: &std::path::Path,
    config_file: Option<&str>,
    file: &str,
    args: &[String],
) -> Result<Option<i32>, Delegated> {
    // `realConfigFile`: `-f`'s file (its real path), else `<f>.lean` before `<f>.toml`.
    let cfg = dir.join(config_file.unwrap_or("lakefile"));
    let config = if cfg.extension().is_some() {
        std::fs::canonicalize(&cfg).ok()
    } else if cfg.with_extension("lean").exists() {
        std::fs::canonicalize(cfg.with_extension("lean")).ok()
    } else {
        std::fs::canonicalize(cfg.with_extension("toml")).ok()
    };
    let Some(config) = config else {
        log_native(args);
        return Ok(Some(2));
    };
    // `resolvePath`: the file's real path, relative to the working directory.
    let path = std::fs::canonicalize(file).unwrap_or_else(|_| PathBuf::from(file));
    if config == path {
        let toolchain = lake_toolchain(dir)?;
        if !toolchain.sysroot.join("bin").join("lean").exists() {
            return Err("lake not next to lean".into());
        }
        let lib = toolchain
            .sysroot
            .join("lib")
            .join("lean")
            .join(format!("libLake_shared{}", std::env::consts::DLL_SUFFIX));
        let setup = serde_json::json!({"name": "lakefile", "isModule": false, "importArts": {},
            "dynlibs": [], "plugins": [{"path": path_str(&lib)}], "options": {}});
        log_native(args);
        println!("{}", super::lean_json::compress(&setup));
        return Ok(Some(0));
    }
    if let Some(log) = std::env::var_os("LAKE_INVALID_CONFIG") {
        use std::io::Write as _;
        let mut e = std::io::stderr();
        let _ = write!(
            e,
            "{}Failed to configure the Lake workspace. Please restart the server after fixing the error above.\n",
            log.to_string_lossy()
        );
        let _ = e.flush();
        log_native(args);
        return Ok(Some(1));
    }
    Ok(None)
}

/// [`setup_file`] once its arguments and header are read.
fn run_setup_file(
    dir: &std::path::Path,
    root_config: Option<&str>,
    file: &str,
    header: Option<super::header::Header>,
    inv: &Invocation,
    args: &[String],
) -> Result<i32, Delegated> {
    if let Some(code) = setup_file_answer(dir, inv.opts.config_file.as_deref(), file, args)? {
        return Ok(code);
    }
    // `resolvePath`: the file's real path, relative to the working directory.
    let path = std::fs::canonicalize(file).unwrap_or_else(|_| PathBuf::from(file));
    let header = match header {
        Some(h) => h,
        None => file_header(&path)?,
    };
    let (ws, toolchain, manifest_missing) = load_toml_workspace_as(dir, root_config)?;
    artifact_cache_unused(&ws)?;
    let (plan, edited) = prepare_setup(ws, toolchain, path, file, header)?;
    lake_dynlibs_fresh(&plan)?;
    if manifest_missing {
        create_manifest(dir, plan.ws.root())?;
    }
    log_native(args);
    Ok(build_setup(&plan, &edited, inv))
}

/// `setupServerModule`'s header when none is given: the file's own (`Lean.parseImports'`).
fn file_header(path: &std::path::Path) -> Result<super::header::Header, Delegated> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("read: {e}"))?;
    Ok(super::header::parse_header(&text).map_err(|_| "header syntax")?)
}

/// The plan that builds the imports of the file at `path` with `header`, and the file as the
/// build sees it (`setupEditedModule` when it is one of the workspace's modules, else
/// `setupExternalModule`).
fn prepare_setup(
    ws: Workspace,
    toolchain: Toolchain,
    path: PathBuf,
    given: &str,
    header: super::header::Header,
) -> Result<(Plan, super::build::EditedFile), Delegated> {
    let module = super::build::find_module_by_src(&ws, &path);
    if let Some((pi, li, _)) = &module
        && super::build::setup_loads_lake_plugins(&ws, *pi, *li)
    {
        return Err(
            "setup-file of a module whose library loads its imports' shared libraries (SLEAN_TUNE=precompile=clang)"
                .to_string()
                .into(),
        );
    }
    let mut roots = Vec::new();
    for imp in &header.imports {
        match ws.find_modules(&imp.module).as_slice() {
            // Lean's own modules need no build, and an import no package provides is ignored, as
            // Lake ignores it (spec 031 FR59: the server reports it).
            [] => {}
            // spec 031 FR56: every provider is built; their disambiguation hashes must agree.
            found => {
                for (pi, li) in found {
                    roots.push((*pi, *li, imp.module.clone()));
                }
            }
        }
    }
    let mut plan = Plan::from_roots(ws, toolchain, roots).map_err(|e| format!("plan: {e}"))?;
    // The `setup-file` job itself, and the `extraDep` job of the file's package (the root's for a
    // file outside the workspace), which `setupEditedModule`/`setupExternalModule` fetch.
    plan.lake_targets = 1;
    plan.count_package_job(module.as_ref().map_or(0, |(pi, _, _)| *pi));
    let edited = super::build::EditedFile {
        file: path,
        given: given.to_string(),
        header,
        module,
    };
    Ok((plan, edited))
}

/// Builds the imports of `edited` and prints its setup, as `lake setup-file` does: its exit code.
fn build_setup(plan: &Plan, edited: &super::build::EditedFile, inv: &Invocation) -> i32 {
    let opts = BuildOptions {
        old: false,
        jobs: lake_jobs(&env_var),
        rehash: inv.opts.rehash,
        no_build: inv.opts.no_build,
        verbose: inv.opts.verbose,
        quiet: inv.opts.quiet,
        dry_run: false,
        silent: false,
        lake_output: true,
        lake_stderr: true,
        ansi: false,
        fail_lv: 3,
        out_lv: None,
        runner: None,
    };
    let mut setup = None;
    let report = plan.build_for(&opts, Some(edited), &mut setup);
    if !report.ok() {
        super::build::lake_write(&opts, &crate::cli::lake_failures(&report));
        if opts.no_build {
            return 3;
        }
        eprintln!("Failed to build module dependencies.");
        return 1;
    }
    match setup {
        Some(Ok(v)) => {
            println!("{}", super::lean_json::compress(&v));
            0
        }
        other => {
            // Lake computes the setup once the imports are built; failing here is slean's bug.
            let e = match other {
                Some(Err(e)) => e,
                _ => "no setup computed".into(),
            };
            eprintln!("error: slean: {e}");
            eprintln!("Failed to build module dependencies.");
            1
        }
    }
}

/// Whether the workspace at `dir` needs Lake's own loader: a `lakefile.lean` at the root, or in a
/// dependency the manifest lists.
fn needs_lake_loader(dir: &std::path::Path) -> bool {
    dir.join("lakefile.lean").exists()
        || (dir.join("lake-manifest.json").is_file() && !all_packages_toml(dir))
}

/// The workspace Lake described, loaded with its configurations, and its toolchain.
fn described_workspace(d: &super::offer::Description) -> Result<(Workspace, Toolchain), String> {
    let toolchain = lake_toolchain(&d.root)?;
    let ws = Workspace::load_described(&d.root, d, &toolchain.lake)
        .map_err(|e| format!("workspace: {e}"))?;
    Ok((ws, toolchain))
}

/// [`described_workspace`] whose root's configuration is the file `-f` names, if any.
fn described_workspace_rooted(
    d: &super::offer::Description,
    config_file: Option<&str>,
) -> Result<(Workspace, Toolchain), String> {
    let Some(f) = config_file else {
        return described_workspace(d);
    };
    let toolchain = lake_toolchain(&d.root)?;
    let ws = Workspace::load_described_rooted(
        &d.root,
        Some(std::path::Path::new(f)),
        d,
        &toolchain.lake,
    )
    .map_err(|e| format!("workspace: {e}"))?;
    Ok((ws, toolchain))
}

/// Lake's probes of the plan's libraries whose `extraDep` only Lake evaluates (spec 031 FR20),
/// through `probe` (Lake's loader in this process, or the warm daemon's Lake), applied to the plan;
/// `Err` when a probe is stale, Lake's own build deciding then.
pub fn probe_plan(
    plan: &mut Plan,
    probe: &mut dyn FnMut(
        &[(PathBuf, String)],
    ) -> Result<Vec<(PathBuf, super::build::LakeProbe)>, String>,
) -> Result<(), String> {
    let needed = plan.probes_needed();
    if needed.is_empty() {
        return Ok(());
    }
    let probes = probe(&needed)?;
    plan.apply_probes(probes).map_err(|e| format!("plan: {e}"))
}

/// A Lake run of the command (`why` names the reason): logged as delegated.
fn ran_through_lake(why: &str, args: &[String], code: i32) -> Result<i32, Delegated> {
    log_line(&format!(
        "delegated (lake loader: {why}): lake {}",
        args.join(" ")
    ));
    Ok(code)
}

/// Lake runs the command on the workspace it loaded (`why` names the reason), or, for a recorded
/// description outside Lean's `main`, the native path runs again inside it (spec 031 FR35).
fn lake_runs(pending: super::offer::Pending, why: &str, args: &[String]) -> Result<i32, Delegated> {
    match pending.lake_runs() {
        Some(code) => ran_through_lake(why, args, code),
        None => Err(Delegated::in_lean()),
    }
}

/// `lake build` of a workspace that needs Lake's loader (spec 031 FR14): Lake loads it in this
/// process and describes it, unless its description is recorded and up to date (FR26); slean
/// builds when it plans the described workspace, else Lake runs the command (on the workspace it
/// already loaded).
fn build_through_lake(inv: &Invocation, args: &[String]) -> Result<i32, Delegated> {
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // The record holds what a plain load reads (FR26): an option that changes what Lake loads
    // (`-K`, `-R`, `--packages`, `-f`, ...) always loads.
    let plain_load = inv.opts.other.is_empty() && inv.opts.config_file.is_none();
    let offered = match lake_sysroot().filter(|_| plain_load) {
        Some(sysroot) => super::offer::offer_cached(args, &dir, &sysroot),
        None => super::offer::offer(args),
    };
    let mut pending = match offered {
        super::offer::Offer::Ran(code) => return ran_through_lake("not described", args, code),
        super::offer::Offer::InLean => return Err(Delegated::in_lean()),
        super::offer::Offer::Described(p) => p,
    };
    let planned = described_workspace_rooted(&pending.description, inv.opts.config_file.as_deref())
        .and_then(|(ws, tc)| {
            if !inv.opts.no_build {
                super::cdn::fill_workspace(&ws, &tc);
            }
            Plan::new_with(ws, tc, &inv.args, fetch_opts(inv).as_ref())
                .map_err(|e| format!("plan: {e}"))
        })
        .and_then(|mut plan| {
            probe_plan(&mut plan, &mut |libs| {
                pending.probe(libs, !inv.opts.no_build)
            })?;
            artifact_cache_unconsulted(&mut plan)?;
            old_mode_unmodeled(&plan, &inv.opts.other)?;
            lake_dynlibs_fresh(&plan)?;
            Ok(plan)
        });
    let plan = match planned {
        Ok(plan) => plan,
        Err(why) => return lake_runs(pending, &why, args),
    };
    drop(pending);
    log_native(args);
    Ok(run_build(&plan, inv))
}

/// `lake setup-file` of a workspace that needs Lake's loader: as [`build_through_lake`], with
/// the header Lake read (`-` is Lake's to read from stdin).
fn setup_file_through_lake(
    inv: &Invocation,
    args: &[String],
    file: &str,
) -> Result<i32, Delegated> {
    let mut pending = match super::offer::offer(args) {
        super::offer::Offer::Ran(code) => return ran_through_lake("not described", args, code),
        super::offer::Offer::InLean => return Err(Delegated::in_lean()),
        super::offer::Offer::Described(p) => p,
    };
    let path = std::fs::canonicalize(file).unwrap_or_else(|_| PathBuf::from(file));
    let header = match &pending.description.header {
        None => file_header(&path).map_err(|d| d.why),
        Some(h) => header_json(&h.to_string()).ok_or_else(|| "header JSON".to_string()),
    };
    let prepared = header.and_then(|h| {
        let (ws, tc) =
            described_workspace_rooted(&pending.description, inv.opts.config_file.as_deref())?;
        artifact_cache_unused(&ws)?;
        let (mut plan, edited) = prepare_setup(ws, tc, path, file, h).map_err(|d| d.why)?;
        // (`setupFile` builds the file's imports: what only Lake builds is built too.)
        probe_plan(&mut plan, &mut |libs| pending.probe(libs, true))?;
        lake_dynlibs_fresh(&plan)?;
        Ok((plan, edited))
    });
    let (plan, edited) = match prepared {
        Ok(p) => p,
        Err(why) => return lake_runs(pending, &why, args),
    };
    drop(pending);
    log_native(args);
    Ok(build_setup(&plan, &edited, inv))
}

/// What Lake does on a workspace's first load when the root requires nothing
/// (`Workspace.updateAndMaterialize`, Lake.Load.Resolve): it reports the missing manifest and the
/// toolchain check (`updateToolchain`: with no dependencies, the root's `lean-toolchain` is the
/// only candidate), then writes the manifest (`Manifest.save`: `Json.pretty`, whose objects list
/// their keys in reverse order, and a newline): the root's name escaped (`Name.toString`, spec 031
/// FR59: `«hello-world»`), its pretty name in the info line. Roots with requirements are left to
/// Lake.
fn create_manifest(dir: &std::path::Path, root: &super::workspace::Package) -> Result<(), String> {
    let cfg = &root.config;
    if !cfg.requires.is_empty() {
        return Err("no manifest".into());
    }
    let name = root.base_name.to_string();
    let pretty = root.pretty_name();
    let toolchain = match std::fs::read_to_string(dir.join("lean-toolchain")) {
        Ok(_) => "already up-to-date",
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => "no toolchain information found",
        Err(_) => return Err("no manifest: unreadable lean-toolchain".into()),
    };
    let json = super::lean_json::pretty(&serde_json::json!({
        "version": "1.3.0",
        "fixedToolchain": cfg.fixed_toolchain,
        "name": name,
        "lakeDir": ".lake",
        "packagesDir": cfg.packages_dir,
        "packages": [],
    })) + "\n";
    eprintln!("info: {pretty}: no previous manifest, creating one from scratch");
    eprintln!("info: toolchain not updated; {toolchain}");
    std::fs::write(dir.join("lake-manifest.json"), json)
        .map_err(|e| format!("writing lake-manifest.json: {e}"))
}

/// Writes the invocation to the `lake-native` log, when on (a record of what ran natively).
fn log_native(args: &[String]) {
    log_line(&format!("native: lake {}", args.join(" ")));
}

/// Writes a line to the `lake-native` log (`SLEAN_LOG=lake-native[=<file>]`), when on: `native: …`
/// for the invocations the Rust path ran, `delegated: …` for those it handed to Lean's Lake.
fn log_line(line: &str) {
    slean_config::logln!("lake-native", "{line}");
}

/// `Lean.toolchain` of the Lean release slean implements (`Init/Meta/Defs.lean`: the origin, `:v`
/// and the release, `leanprover/lean4:v4.36.0`, `leanprover/lean4:v4.37.0-rc2`; no `v` before
/// v4.36.0), which Lake reports when it is collocated with its Lean.
pub(super) fn lean_toolchain() -> String {
    let v = if slean_version::HAS_TOOLCHAIN_V_PREFIX {
        "v"
    } else {
        ""
    };
    format!("leanprover/lean4:{v}{}", slean_version::LEAN_RELEASE_STR)
}

/// `Lean.githash` of the Lean release slean implements.
const LEAN_GITHASH: &str = slean_version::LEAN_GITHASH;

/// `findElanInstall?` (Lake/Config/InstallPath.lean): Elan, when `ELAN_HOME` is set (as Elan's
/// proxies set it), as `ELAN` names it, else `elan` on `PATH`; `None` without `ELAN_HOME` or with
/// a blank `ELAN`.
pub(super) fn elan_binary() -> Option<String> {
    std::env::var_os("ELAN_HOME")?;
    let elan = env_var("ELAN").unwrap_or_else(|| "elan".to_string());
    (!elan.trim().is_empty()).then_some(elan)
}

fn env_var(k: &str) -> Option<String> {
    std::env::var(k).ok()
}

/// How many jobs a build runs at once: as many as Lean's task pool has threads, which bounds
/// Lake's own build (`LEAN_NUM_THREADS`, a positive number; else the machine's parallelism).
/// perf-corpus-lake: with `LEAN_NUM_THREADS=8` on 192 cores, stock Lake kept ~8.5 cores busy
/// while slean's build ran ~92 `lean` processes at once.
pub(crate) fn lake_jobs(env_var: &dyn Fn(&str) -> Option<String>) -> usize {
    env_var("LEAN_NUM_THREADS")
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|n| *n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
}

/// `envToBool?` (`Lake.Config.InstallPath`).
pub(crate) fn env_to_bool(s: &str) -> Option<bool> {
    match s.to_ascii_lowercase().as_str() {
        "y" | "yes" | "t" | "true" | "on" | "1" => Some(true),
        "n" | "no" | "f" | "false" | "off" | "0" => Some(false),
        _ => None,
    }
}

/// Lake's `joinRelative` (`Lake.Util.FilePath`), the `/` of Lake's paths: either side `.` gives
/// the other; otherwise `FilePath.join` (an absolute right side replaces the left).
fn join_rel(a: &str, b: &str) -> String {
    if b == "." {
        a.to_string()
    } else if a == "." || b.starts_with('/') {
        b.to_string()
    } else {
        format!("{a}/{b}")
    }
}

/// `getSearchPath`: the variable split at `:`, empty entries kept (`SearchPath.parse`).
fn search_path(k: &str) -> Vec<String> {
    env_var(k)
        .map(|v| v.split(':').map(str::to_string).collect())
        .unwrap_or_default()
}

fn path_str(p: &std::path::Path) -> String {
    p.display().to_string()
}

/// `lake env` (`Lake.CLI.Main`'s `lake.env`, `Lake.Env.vars` without a configuration and
/// `Workspace.augmentedEnvVars` with one): the variables printed as `VAR=value`, or the command
/// run with them (an unset value removes the variable). Covered: slean's `lake` collocated with
/// its `lean` (Lake's joint home), in a directory without a configuration, a `lakefile.toml`
/// workspace with a manifest whose packages all use `lakefile.toml`, or a workspace that needs
/// Lake's loader whose plain load is recorded (spec 031 FR26: the description a build recorded,
/// as `lake exe` reads it).
fn lake_env(inv: &Invocation, cli_args: &[String]) -> Result<i32, Delegated> {
    // `Env.compute` comes before the load (`mkLoadConfig`): an invalid `LAKE_PKG_URL_MAP` first.
    lake_pkg_url_map().map_err(Delegated::cli)?;
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // `lake env` (Lake/CLI/Main.lean): `mkLoadConfig`, then the workspace's augmented environment
    // when a configuration exists (loaded as `loadWorkspace` loads it: decoded here, else through
    // Lake's loader in this process, spec 031 FR35), else the environment's own variables.
    if std::fs::canonicalize(&dir).is_err() {
        return Err(Delegated::cli(format!(
            "workspace directory not found: {}",
            dir.display()
        )));
    }
    let rel = inv.opts.config_file.as_deref().unwrap_or("lakefile");
    let file = dir.join(rel);
    let config_exists = if std::path::Path::new(rel).extension().is_some() {
        file.exists()
    } else {
        file.with_extension("lean").exists() || file.with_extension("toml").exists()
    };
    let ws = if config_exists {
        let (ws, _, manifest_missing) = load_recorded_or_toml(inv, cli_args, "env")?;
        if manifest_missing {
            create_manifest(&dir, ws.root())?;
        }
        Some(ws)
    } else {
        None
    };
    let vars = augmented_env(ws.as_ref()).map_err(|e| e.delegated("env: environment"))?;
    let mut args = vec!["env".to_string()];
    args.extend(inv.args.iter().cloned());
    log_native(&args);
    if let Some((cmd, rest)) = inv.args.split_first() {
        return Ok(spawn_with_env(cmd, rest, &vars));
    }
    let mut out = String::new();
    for (k, v) in &vars {
        out.push_str(&format!("{k}={}\n", v.as_deref().unwrap_or("")));
    }
    use std::io::Write;
    let _ = std::io::stdout().lock().write_all(out.as_bytes());
    Ok(0)
}

/// Runs `cmd` with `rest` under Lake's augmented environment `vars` (`Lake.env`: each variable set,
/// or unset for `None`): its exit code (128 plus the signal that ended it).
fn spawn_with_env(cmd: &str, rest: &[String], vars: &[(&str, Option<String>)]) -> i32 {
    let mut c = std::process::Command::new(cmd);
    c.args(rest);
    for (k, v) in vars {
        match v {
            Some(v) => c.env(k, v),
            None => c.env_remove(k),
        };
    }
    match c.status() {
        Ok(st) => {
            #[cfg(unix)]
            {
                use std::os::unix::process::ExitStatusExt;
                st.code()
                    .or_else(|| st.signal().map(|s| 128 + s))
                    .unwrap_or(1)
            }
            #[cfg(not(unix))]
            {
                st.code().unwrap_or(1)
            }
        }
        // What Lean's runtime prints when `IO.Process.spawn` cannot execute the command.
        Err(_) => {
            eprintln!("could not execute external process '{cmd}'");
            255
        }
    }
}

/// `computePkgUrlMap` (Lake/Config/Env.lean, through `FromJson (NameMap String)`):
/// `LAKE_PKG_URL_MAP`'s package names and Git URLs, its object's keys read in order (a later
/// spelling of a name replacing an earlier one), or Lake's error (`CliError.invalidEnv`).
pub(crate) fn lake_pkg_url_map() -> Result<Vec<(super::hash::Name, String)>, String> {
    let Some(text) = env_var("LAKE_PKG_URL_MAP") else {
        return Ok(Vec::new());
    };
    let invalid = |e: String| format!("'LAKE_PKG_URL_MAP' has invalid JSON: {e}");
    let json = super::lean_json_parse::parse(&text).map_err(invalid)?;
    let Some(obj) = json.as_object() else {
        return Err(invalid(format!(
            "expected a `NameMap`, got '{}'",
            super::lean_json::compress(&json)
        )));
    };
    // (Lean's object is ordered by its keys.)
    let mut keys: Vec<&String> = obj.keys().collect();
    keys.sort();
    let mut map: Vec<(super::hash::Name, String)> = Vec::new();
    for k in keys {
        let name = super::config::string_to_name(k);
        if name.is_anonymous() {
            return Err(invalid(format!("expected a `Name`, got '{k}'")));
        }
        let Some(url) = obj[k].as_str() else {
            return Err(invalid("String expected".into()));
        };
        match map.iter_mut().find(|(n, _)| *n == name) {
            Some(e) => e.1 = url.to_string(),
            None => map.push((name, url.to_string())),
        }
    }
    Ok(map)
}

/// Why [`augmented_env`] has no environment: Lake computes it, or Lake's error for it.
enum EnvError {
    Lake(&'static str),
    Invalid(String),
}

impl EnvError {
    /// As a native command declines (`what`: the command's environment) or fails as Lake does.
    fn delegated(self, what: &'static str) -> Delegated {
        match self {
            EnvError::Lake(why) => Delegated::from(format!("{what}: {why}")),
            EnvError::Invalid(msg) => Delegated::cli(msg),
        }
    }
}

/// Lake's augmented environment for `ws` (none outside a workspace): `Lake.Env.vars`, what
/// `lake env` prints and every command Lake runs gets; Lake's computation for an overridden
/// `lean`, a bootstrap root or no `lean` beside this `lake`; Lake's error for an invalid
/// `LAKE_PKG_URL_MAP`.
fn augmented_env(ws: Option<&Workspace>) -> Result<Vec<(&'static str, Option<String>)>, EnvError> {
    let url_map = lake_pkg_url_map().map_err(EnvError::Invalid)?;
    let exe = std::env::current_exe().map_err(|_| EnvError::Lake("no executable path"))?;
    let bin = exe.parent().ok_or(EnvError::Lake("no executable path"))?;
    let lean_bin = if cfg!(windows) { "lean.exe" } else { "lean" };
    if !bin.join(lean_bin).exists() {
        return Err(EnvError::Lake("no lean beside lake"));
    }
    let sys = path_str(bin.parent().ok_or(EnvError::Lake("no sysroot"))?);
    // `findInstall?`: with `LAKE_OVERRIDE_LEAN`, Lean's installation is `findLeanInstall?`'s
    // (`LEAN_SYSROOT`, else `LEAN`'s or `PATH`'s `lean --print-prefix`), Lake's stays this one.
    let overridden = env_var("LAKE_OVERRIDE_LEAN")
        .as_deref()
        .and_then(env_to_bool)
        .unwrap_or(false);
    let lean_sys = if overridden {
        match env_var("LEAN_SYSROOT") {
            Some(s) => s,
            None => {
                let lean = match env_var("LEAN") {
                    Some(l) if l.trim().is_empty() => {
                        return Err(EnvError::Lake("LAKE_OVERRIDE_LEAN without Lean"));
                    }
                    Some(l) => l,
                    None => "lean".into(),
                };
                let out = std::process::Command::new(&lean)
                    .arg("--print-prefix")
                    .output()
                    .ok()
                    .filter(|o| o.status.success())
                    .ok_or(EnvError::Lake("LAKE_OVERRIDE_LEAN without Lean"))?;
                String::from_utf8_lossy(&out.stdout).trim().to_string()
            }
        }
    } else {
        sys.clone()
    };
    // (A bootstrap root, Lean's own: the system cache, and no `LEAN_GITHASH`.)
    // `toJson env.pkgUrlMap |>.compress`: the names as `Name.toString` prints them, in order.
    let url_map_json = super::lean_json::compress(&serde_json::Value::Object(
        url_map
            .iter()
            .map(|(n, u)| (n.to_string(), serde_json::Value::String(u.clone())))
            .collect(),
    ));
    // `findElanInstall?`.
    let elan = match env_var("ELAN_HOME") {
        Some(home) => {
            let elan = env_var("ELAN").unwrap_or_else(|| "elan".into());
            if elan.trim().is_empty() {
                None
            } else {
                Some((elan, home))
            }
        }
        None => None,
    };
    let toolchain = env_var("ELAN_TOOLCHAIN").unwrap_or_else(lean_toolchain);
    let home = env_var("HOME");
    // `Env.compute.addCacheDirs`: `lakeCache?`.
    let lake_cache: Option<String> = match env_var("LAKE_CACHE_DIR") {
        Some(d) if d.is_empty() => None,
        Some(d) => Some(d),
        None => match &elan {
            Some((_, h)) if !toolchain.is_empty() => {
                // `ElanInstall.toolchainDir` with `toolchain2Dir`.
                let t = toolchain.replace('/', "--").replace(':', "---");
                Some(join_rel(
                    &join_rel(&join_rel(&join_rel(h, "toolchains"), &t), "lake"),
                    "cache",
                ))
            }
            _ => env_var("XDG_CACHE_HOME")
                .or_else(|| home.as_ref().map(|h| join_rel(h, ".cache")))
                .map(|c| join_rel(&c, "lake")),
        },
    };
    let bin_dir = join_rel(&sys, "bin");
    let lean_bin_dir = join_rel(&lean_sys, "bin");
    // `LeanInstall.get`: `ar` and `cc` (`leanCc?` is set only for a custom compiler).
    let ar = env_var("LEAN_AR").unwrap_or_else(|| {
        let a = join_rel(&lean_bin_dir, "llvm-ar");
        if std::path::Path::new(&a).exists() {
            a
        } else {
            env_var("AR").unwrap_or_else(|| "ar".into())
        }
    });
    let lean_cc = match env_var("LEAN_CC") {
        Some(cc) => Some(cc),
        None if std::path::Path::new(&join_rel(&lean_bin_dir, "clang")).exists() => None,
        None => Some(env_var("CC").unwrap_or_else(|| "cc".into())),
    };
    let trim_url = |u: String| u.strip_suffix('/').map(str::to_string).unwrap_or(u);
    let lean_lib_dir = join_rel(&join_rel(&sys, "lib"), "lean");
    // `Env.baseVars`.
    let mut vars: Vec<(&'static str, Option<String>)> = vec![
        ("ELAN", elan.as_ref().map(|e| e.0.clone())),
        ("ELAN_HOME", elan.as_ref().map(|e| e.1.clone())),
        (
            "ELAN_TOOLCHAIN",
            Some(toolchain.clone()).filter(|t| !t.is_empty()),
        ),
        ("LAKE", Some(join_rel(&bin_dir, "lake"))),
        ("LAKE_HOME", Some(sys.clone())),
        (
            "LAKE_CONFIG",
            Some(
                env_var("LAKE_CONFIG")
                    .or_else(|| {
                        home.as_ref()
                            .map(|h| join_rel(&join_rel(h, ".lake"), "config.toml"))
                    })
                    .unwrap_or_default(),
            ),
        ),
        ("LAKE_PKG_URL_MAP", Some(url_map_json)),
        ("LAKE_NO_CACHE", Some(lake_no_cache().to_string())),
        (
            "LAKE_CACHE_KEY",
            env_var("LAKE_CACHE_KEY").map(|k| k.trim().to_string()),
        ),
        (
            "LAKE_CACHE_ARTIFACT_ENDPOINT",
            env_var("LAKE_CACHE_ARTIFACT_ENDPOINT").map(trim_url),
        ),
        (
            "LAKE_CACHE_REVISION_ENDPOINT",
            env_var("LAKE_CACHE_REVISION_ENDPOINT").map(trim_url),
        ),
        (
            "LAKE_CACHE_SERVICE",
            env_var("LAKE_CACHE_SERVICE").map(|k| k.trim().to_string()),
        ),
        ("LEAN", Some(join_rel(&lean_bin_dir, "lean"))),
        ("LEAN_SYSROOT", Some(lean_sys.clone())),
        ("LEAN_AR", Some(ar)),
        ("LEAN_CC", lean_cc),
    ];
    let env_bool = |k: &str| env_var(k).as_deref().and_then(env_to_bool);
    let show_bool = |b: Option<bool>| Some(b.map(|b| b.to_string()).unwrap_or_default());
    // The workspace's directories (`Workspace.binPath`, `leanPath`, `leanSrcPath`,
    // `sharedLibPath`): Lake's folds put the last package first except for shared libraries.
    let (mut ws_bin, mut ws_lib, mut ws_src, mut ws_shared) = (vec![], vec![], vec![], vec![]);
    if let Some(ws) = ws {
        for p in ws.packages.iter().rev() {
            let dir = path_str(&p.dir);
            let build = join_rel(&dir, &path_str(&p.config.build_dir));
            ws_bin.push(join_rel(&build, &path_str(&p.config.bin_dir)));
            ws_lib.push(join_rel(&build, &path_str(&p.config.lean_lib_dir)));
            let src = join_rel(&dir, &path_str(&p.config.src_dir));
            for l in &p.config.lean_libs {
                ws_src.push(join_rel(&src, &path_str(&l.src_dir)));
            }
        }
        for p in &ws.packages {
            let build = join_rel(&path_str(&p.dir), &path_str(&p.config.build_dir));
            ws_shared.push(join_rel(&build, &path_str(&p.config.native_lib_dir)));
        }
    }
    let root = ws.map(|w| w.root());
    let (cache_dir, artifact_cache, restore_artifacts) = match root {
        // `Workspace.lakeCache` and the root package's settings under the environment's.
        // (`computeLakeCache`: a bootstrap root's is the system cache.)
        Some(r) => (
            Some(
                if r.config.bootstrap {
                    lake_system_cache(&env_var).map(|p| path_str(&p))
                } else {
                    lake_cache
                }
                .unwrap_or_else(|| join_rel(&join_rel(&path_str(&r.dir), ".lake"), "cache")),
            ),
            show_bool(env_bool("LAKE_ARTIFACT_CACHE").or(r.config.enable_artifact_cache)),
            show_bool(env_bool("LAKE_RESTORE_ARTIFACTS").or(r.config.restore_all_artifacts)),
        ),
        None => (
            Some(lake_cache.unwrap_or_default()),
            show_bool(env_bool("LAKE_ARTIFACT_CACHE")),
            show_bool(env_bool("LAKE_RESTORE_ARTIFACTS")),
        ),
    };
    let mut lean_path = ws_lib;
    lean_path.push(lean_lib_dir.clone());
    lean_path.extend(search_path("LEAN_PATH"));
    let mut src_path = ws_src;
    src_path.push(join_rel(&join_rel(&join_rel(&sys, "src"), "lean"), "lake"));
    src_path.extend(search_path("LEAN_SRC_PATH"));
    let mut path = ws_bin;
    // `Env.path`: Lake's `bin`, then Lean's when it differs.
    path.push(bin_dir.clone());
    if lean_bin_dir != bin_dir {
        path.push(lean_bin_dir.clone());
    }
    path.extend(search_path("PATH"));
    // `LeanInstall.sharedLibPath`: Lean's.
    let mut shared = vec![
        join_rel(&join_rel(&lean_sys, "lib"), "lean"),
        join_rel(&lean_sys, "lib"),
    ];
    shared.extend(ws_shared);
    shared.extend(search_path("LD_LIBRARY_PATH"));
    // `Env.leanGithash`: the override, else Lean's (`lean --githash` when not collocated).
    let githash = env_var("LEAN_GITHASH")
        .filter(|g| !g.is_empty())
        .unwrap_or_else(|| {
            if overridden {
                std::process::Command::new(join_rel(&lean_bin_dir, "lean"))
                    .arg("--githash")
                    .output()
                    .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
                    .unwrap_or_default()
            } else {
                LEAN_GITHASH.into()
            }
        });
    let bootstrap = root.is_some_and(|r| r.config.bootstrap);
    vars.push(("LAKE_CACHE_DIR", cache_dir));
    vars.push(("LAKE_ARTIFACT_CACHE", artifact_cache));
    vars.push(("LAKE_RESTORE_ARTIFACTS", restore_artifacts));
    vars.push(("LEAN_PATH", Some(lean_path.join(":"))));
    vars.push(("LEAN_SRC_PATH", Some(src_path.join(":"))));
    vars.push(("LEAN_GITHASH", if bootstrap { None } else { Some(githash) }));
    vars.push(("PATH", Some(path.join(":"))));
    vars.push(("LD_LIBRARY_PATH", Some(shared.join(":"))));
    Ok(vars)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR10: Lake's paths as release `lake env` prints them for these configurations.
    #[test]
    fn join_relative_as_lake() {
        // `srcDir = "./x"`, library `srcDir = "lib"`: `/tmp/srcd/./x/lib`.
        assert_eq!(
            join_rel(&join_rel("/tmp/srcd", "./x"), "lib"),
            "/tmp/srcd/./x/lib"
        );
        // `srcDir = "x/."`, library `srcDir = "./lib"`: `/tmp/srcd/x/././lib`.
        assert_eq!(
            join_rel(&join_rel("/tmp/srcd", "x/."), "./lib"),
            "/tmp/srcd/x/././lib"
        );
        // Defaults (`.` twice): the package directory itself.
        assert_eq!(
            join_rel(&join_rel("/tmp/archtest", "."), "."),
            "/tmp/archtest"
        );
        // `buildDir = "b/"`: `/tmp/srcd/b//lib/lean`; an absolute library `srcDir` replaces.
        assert_eq!(
            join_rel(&join_rel("/tmp/srcd", "b/"), "lib/lean"),
            "/tmp/srcd/b//lib/lean"
        );
        assert_eq!(join_rel("/tmp/srcd", "/abs"), "/abs");
        assert_eq!(join_rel(".", "x"), "x");
    }

    /// spec 031 FR10: the toolchain and commit Lake's environment names by default are those of the
    /// Lean release slean is built for, not a fixed one.
    #[test]
    fn lake_env_names_the_target_toolchain() {
        let t = lean_toolchain();
        assert_eq!(
            slean_version::LeanMinor::parse(&t),
            Ok(slean_version::TARGET),
            "{t}"
        );
        assert!(t.ends_with(slean_version::LEAN_RELEASE_STR), "{t}");
        if slean_version::TARGET == slean_version::LeanMinor::V4_36 {
            assert_eq!(t, "leanprover/lean4:v4.36.0");
            assert_eq!(LEAN_GITHASH, "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9");
        }
    }

    /// spec 031 FR10: `envToBool?`.
    #[test]
    fn env_to_bool_as_lake() {
        for s in ["y", "YES", "t", "True", "on", "1"] {
            assert_eq!(env_to_bool(s), Some(true));
        }
        for s in ["n", "No", "f", "FALSE", "off", "0"] {
            assert_eq!(env_to_bool(s), Some(false));
        }
        assert_eq!(env_to_bool(""), None);
        assert_eq!(env_to_bool("2"), None);
    }

    /// spec 031 FR12: `setup-file` reads a header natively only as Lean's derived `FromJson`
    /// would read it, every field present; anything else goes to Lake, which reports it.
    #[test]
    fn setup_file_headers_as_lake_reads_them() {
        let h = header_json(
            "{\"isModule\":true,\"imports\":[{\"module\":\"Foo.A\",\"isMeta\":false,\"isExported\":true,\"importAll\":true}]}\n",
        )
        .unwrap();
        assert!(h.is_module);
        assert_eq!(h.imports.len(), 1);
        assert_eq!(h.imports[0].module.to_string(), "Foo.A");
        assert!(h.imports[0].import_all && h.imports[0].is_exported && !h.imports[0].is_meta);
        assert!(header_json("{\"isModule\":false,\"imports\":[]}").is_some());
        // A missing field, a wrong type, escaped names, truncated JSON: Lake's to report.
        assert!(header_json("{\"imports\":[]}").is_none());
        assert!(header_json("{\"isModule\":1,\"imports\":[]}").is_none());
        assert!(header_json("{\"isModule\":false,\"imports\":[{\"module\":\"Foo\"}]}").is_none());
        assert!(header_json(
            "{\"isModule\":false,\"imports\":[{\"module\":\"«a.b»\",\"isMeta\":false,\"isExported\":true,\"importAll\":false}]}"
        )
        .is_none());
        assert!(header_json("{\"isModule\":tru").is_none());
    }

    /// spec 031 FR1: `-K` and `-R` are a native build's options (they change only a `lakefile.lean`'s
    /// elaboration, which Lake's loader does); any other unhandled option is not.
    #[test]
    fn config_options_are_native() {
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        assert_eq!(unhandled_option(&s(&[])), None);
        assert_eq!(
            unhandled_option(&s(&["-R", "-K", "env=dev", "--reconfigure"])),
            None
        );
        assert_eq!(
            unhandled_option(&s(&["-K", "a=b", "--fail-fast"])),
            Some("--fail-fast")
        );
        assert_eq!(unhandled_option(&s(&["--old", "-R"])), None);
        assert_eq!(unhandled_option(&s(&["-U"])), Some("-U"));
    }

    /// spec 031 FR37: a build runs as many jobs at once as Lean's task pool has threads
    /// (`LEAN_NUM_THREADS`), the machine's parallelism without it or with a value that is no
    /// positive number.
    #[test]
    fn jobs_follow_lean_num_threads() {
        let cores = std::thread::available_parallelism().map_or(4, |n| n.get());
        let with = |v: Option<&'static str>| {
            lake_jobs(&move |k: &str| {
                (k == "LEAN_NUM_THREADS")
                    .then_some(v)
                    .flatten()
                    .map(str::to_string)
            })
        };
        assert_eq!(with(Some("8")), 8);
        assert_eq!(with(Some(" 3 ")), 3);
        assert_eq!(with(None), cores);
        assert_eq!(with(Some("0")), cores);
        assert_eq!(with(Some("lots")), cores);
    }

    /// spec 031 FR15: Lake's artifact cache, when Lake writes it for every package
    /// (`LAKE_ARTIFACT_CACHE`, tests/lake/tests/cache) or holds what Lake would restore in the
    /// cache it reads (`LAKE_CACHE_DIR`, empty for the workspace's own): any artifact without the
    /// scopes sends the build to Lake (tests/lake/tests/ltar); with the workspace's scopes, the
    /// scopes holding mappings, which a dry run of the plan then weighs.
    #[test]
    fn artifact_caches_go_to_lake() {
        let root = std::env::temp_dir().join(format!("slean-artcache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let env = |vars: &'static [(&'static str, &'static str)]| {
            move |k: &str| {
                vars.iter()
                    .find(|(n, _)| *n == k)
                    .map(|(_, v)| v.to_string())
            }
        };
        let local = env(&[("LAKE_CACHE_DIR", "")]);
        let written = env(&[("LAKE_CACHE_DIR", ""), ("LAKE_ARTIFACT_CACHE", "true")]);
        assert_eq!(artifact_cache_use_with(&root, None, &local), CacheUse::None);
        assert_eq!(
            artifact_cache_use_with(&root, None, &written),
            CacheUse::Lake
        );
        let arts = root.join(".lake/cache/artifacts");
        std::fs::create_dir_all(&arts).unwrap();
        // An empty artifact directory holds nothing to restore.
        assert_eq!(artifact_cache_use_with(&root, None, &local), CacheUse::None);
        std::fs::write(arts.join("0123.olean"), "x").unwrap();
        assert_eq!(artifact_cache_use_with(&root, None, &local), CacheUse::Lake);
        // spec 031 FR15: with the workspace's scopes, only their mappings count (Lake looks a
        // stale artifact up under its package's scope alone): another project's leave it native.
        let scopes = ["root".to_string(), "dep".to_string()];
        let outputs = root.join(".lake/cache/outputs");
        std::fs::create_dir_all(outputs.join("other")).unwrap();
        std::fs::write(outputs.join("other/12ab.json"), "{}").unwrap();
        assert_eq!(
            artifact_cache_use_with(&root, Some(&scopes), &local),
            CacheUse::None
        );
        std::fs::create_dir_all(outputs.join("dep")).unwrap();
        assert_eq!(
            artifact_cache_use_with(&root, Some(&scopes), &local),
            CacheUse::None,
            "an empty scope"
        );
        std::fs::write(outputs.join("dep/34cd.json"), "{}").unwrap();
        assert_eq!(
            artifact_cache_use_with(&root, Some(&scopes), &local),
            CacheUse::Scopes(vec![1])
        );
        assert_eq!(
            artifact_cache_use_with(&root, Some(&scopes[..1]), &written),
            CacheUse::Lake
        );
        let _ = std::fs::remove_dir_all(&root);
    }
}
