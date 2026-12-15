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

/// Whether every package the manifest in `dir` lists is present, configured by `lakefile.lean` or
/// `lakefile.toml`.
fn all_packages_present(dir: &std::path::Path) -> bool {
    manifest_packages(dir).is_some_and(|pkgs| {
        pkgs.iter()
            .all(|p| p.join("lakefile.toml").is_file() || p.join("lakefile.lean").is_file())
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
}

// ----- `lake build` in a warm daemon (spec 030 FR19)

/// Whether `lake <args>` may go to a warm daemon (spec 030 FR19), as far as can be told without
/// loading the workspace: a `build` the native path takes (its options, slean's `lake` on, no
/// terminal on standard output or error), of a workspace with its manifest and every package the
/// manifest lists present, without Lake's artifact cache. Loading such a workspace fetches no
/// dependency and writes no manifest; it writes only what a cold `lake` writes as it loads (a
/// `lakefile.lean` elaborated into its `.olean`), so a request the daemon declines runs cold with
/// the same result. `Err` names why not.
pub fn daemon_routable(args: &[String]) -> Result<(), String> {
    if slean_config::off("lake-native") {
        return Err("SLEAN_OFF=lake-native".into());
    }
    if super::offer::is_child(args) {
        return Err("--slean-describe".into());
    }
    let mut inv = Invocation::parse(args).map_err(|_| "arguments")?;
    if inv.command.as_deref() != Some("build") {
        return Err("not a build".into());
    }
    inv.process_options().map_err(|_| "arguments")?;
    if !inv.opts.other.is_empty() || inv.opts.wants_help || inv.opts.json {
        return Err("options".into());
    }
    if inv.opts.config_file.is_some() {
        return Err("option -f".into());
    }
    {
        use std::io::IsTerminal;
        if std::io::stdout().is_terminal() || std::io::stderr().is_terminal() {
            return Err("terminal".into());
        }
    }
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    workspace_present(&dir)
}

/// [`daemon_routable`]'s conditions on the workspace in `dir`: configured (by `lakefile.lean` or
/// `lakefile.toml`), with its manifest, every package it lists present, Lake's artifact cache
/// unused.
pub fn workspace_present(dir: &std::path::Path) -> Result<(), String> {
    workspace_present_with(dir, &env_var)
}

/// [`workspace_present`] with `env_var` as the environment.
fn workspace_present_with(
    dir: &std::path::Path,
    env_var: &dyn Fn(&str) -> Option<String>,
) -> Result<(), String> {
    if !dir.join("lakefile.toml").is_file() && !dir.join("lakefile.lean").is_file() {
        return Err("no configuration file".into());
    }
    if !dir.join("lake-manifest.json").is_file() {
        return Err("no manifest".into());
    }
    if !all_packages_present(dir) {
        return Err("a dependency is missing".into());
    }
    if artifact_cache_in_use_with(dir, None, env_var) {
        return Err("artifact cache".into());
    }
    Ok(())
}

/// A `lake build` planned from the workspace a warm daemon's Lake loaded (spec 030 FR19).
pub struct Planned {
    plan: Plan,
    inv: Invocation,
}

/// Plans `lake <args>` from the workspace a warm daemon's Lake loaded, described as
/// lean-patches/0071 describes it (`description`, its JSON), as [`build_through_lake`] plans a
/// child's description: `probe` answers Lake's probes of the plan's libraries that need custom
/// targets (spec 031 FR20), as JSON (`probes.json`'s). `Err` names why not; nothing is printed
/// then.
pub fn plan_described(
    args: &[String],
    description: &str,
    probe: &mut dyn FnMut(&[(PathBuf, String)]) -> String,
) -> Result<Planned, String> {
    let mut inv = Invocation::parse(args).map_err(|_| "arguments")?;
    inv.process_options().map_err(|_| "arguments")?;
    let desc = super::offer::parse_description(description)?;
    let (ws, toolchain) = described_workspace(&desc)?;
    if !inv.opts.no_build {
        super::cdn::fill_workspace(&ws, &toolchain);
    }
    let mut plan = Plan::new(ws, toolchain, &inv.args).map_err(|e| format!("plan: {e}"))?;
    probe_plan(&mut plan, &mut |libs| {
        super::offer::parse_probes(&probe(libs))
    })?;
    Ok(Planned { plan, inv })
}

/// Builds what [`plan_described`] planned, with Lake's report: the exit code.
pub fn run_planned(planned: &Planned, args: &[String]) -> i32 {
    log_native(args);
    run_build(&planned.plan, &planned.inv)
}

/// Why an invocation goes to Lean's Lake (logged), and its replacement arguments, if any.
struct Delegated {
    why: String,
    args: Option<Vec<String>>,
}

impl From<String> for Delegated {
    fn from(why: String) -> Delegated {
        Delegated { why, args: None }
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
/// `lakefile.lean` through Lake's own loader (see `offer`); and `lake env [cmd args...]` (see
/// `lake_env`).
pub fn try_lake(args: &[String]) -> Lake {
    // On by default since Lake's tests pass with it (95 of 95, the same build outputs as Lean's
    // Lake gives); `SLEAN_OFF=lake-native` turns it off.
    if slean_config::off("lake-native") {
        return Lake::Delegate(None);
    }
    // The native Lake follows Lean v4.36's (spec 036 FR2): v4.37's Lake changed the builds it
    // covers (a source changed during the build is an error, module-system imports, traces), so
    // there every command goes to that version's own Lake.
    if slean_version::TARGET.minor() >= 37 {
        return Lake::Delegate(None);
    }
    // The child side of `offer`: Lean's Lake, unchanged.
    if super::offer::is_child(args) {
        return Lake::Delegate(None);
    }
    match try_native(args) {
        Ok(code) => Lake::Ran(code),
        Err(d) => {
            log_line(&format!("delegated ({}): lake {}", d.why, args.join(" ")));
            Lake::Delegate(d.args)
        }
    }
}

/// The native run's exit code, or why the invocation goes to Lean's Lake.
fn try_native(args: &[String]) -> Result<i32, Delegated> {
    let mut inv = Invocation::parse(args).map_err(|_| "arguments")?;
    if inv.command.as_deref() == Some("env")
        && inv.opts.other.is_empty()
        && !inv.opts.wants_help
        && inv.opts.config_file.is_none()
    {
        return lake_env(&inv).ok_or_else(|| "env: not covered".into());
    }
    if inv.command.as_deref() == Some("setup-file") {
        return setup_file(&mut inv, args);
    }
    if matches!(inv.command.as_deref(), Some("exe" | "exec")) {
        return lake_exe(&inv, args);
    }
    if inv.command.as_deref() != Some("build") {
        return Err(format!("command {}", inv.command.as_deref().unwrap_or("none")).into());
    }
    inv.process_options().map_err(|_| "arguments")?;
    if let Some(o) = unhandled_option(&inv.opts.other) {
        return Err(format!("option {o}").into());
    }
    if inv.opts.wants_help || inv.opts.json || inv.opts.config_file.is_some() {
        return Err("option -h/-J/-f".into());
    }
    // A terminal gets Lake's ANSI mode natively (spec 031 FR23: `BuildOptions::ansi`).
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // spec 037 FR9: the CDN's assets fetched while the workspace is described.
    let _prefetch = (!inv.opts.no_build).then(|| super::cdn::prefetch(&dir));
    if needs_lake_loader(&dir) {
        return build_through_lake(&inv, args);
    }
    let (ws, toolchain, manifest_missing) = load_toml_workspace(&dir)?;
    if !inv.opts.no_build {
        super::cdn::fill_workspace(&ws, &toolchain);
    }
    let plan = Plan::new(ws, toolchain, &inv.args).map_err(|e| format!("plan: {e}"))?;
    if manifest_missing {
        create_manifest(&dir, plan.ws.root())?;
    }
    log_native(args);
    Ok(run_build(&plan, &inv))
}

/// Builds `plan` as `lake build` does: its exit code.
fn run_build(plan: &Plan, inv: &Invocation) -> i32 {
    run_build_as(plan, inv, false)
}

/// [`run_build`], or, for `exe`, as `lake exe` builds its executable: `mkBuildConfig`'s defaults,
/// the monitor on standard error (Lake's `AnsiMode` then follows standard error) and no success
/// summary (`showSuccess := false`).
fn run_build_as(plan: &Plan, inv: &Invocation, exe: bool) -> i32 {
    // `lake build` with no targets where the root package has no default targets: Lake warns
    // (unless `--allow-empty`), fails when warnings fail (`failLv`), else builds nothing
    // ("Nothing to build.", the empty plan's summary).
    if !exe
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
        jobs: std::thread::available_parallelism().map_or(4, |n| n.get()),
        rehash: inv.opts.rehash,
        no_build: inv.opts.no_build,
        verbose: inv.opts.verbose,
        quiet: inv.opts.quiet,
        dry_run: false,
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
    if exe && report.ok() {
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
    if let Some(o) = unhandled_option(&inv.opts.other) {
        return Err(format!("option {o}").into());
    }
    if inv.opts.wants_help || inv.opts.json || inv.opts.config_file.is_some() {
        return Err("option -h/-J/-f".into());
    }
    // Lake reports a missing target its way.
    let Some((spec, exe_args)) = inv.args.split_first() else {
        return Err("exe: no executable target".into());
    };
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    let (ws, toolchain, manifest_missing) = if needs_lake_loader(&dir) {
        // `-K`/`-R` change what the elaboration makes: not the recorded load's.
        if !inv.opts.other.is_empty() {
            return Err("exe: lakefile.lean with -K/-R".into());
        }
        let sysroot = lake_sysroot().ok_or("exe: no sysroot")?;
        let key = super::describe_cache::key(&dir, &sysroot).ok_or("exe: no description key")?;
        let text = super::describe_cache::lookup(&key).ok_or("exe: no recorded description")?;
        let d =
            super::offer::parse_description(&text).map_err(|e| format!("exe: description: {e}"))?;
        let (ws, toolchain) = described_workspace(&d)?;
        (ws, toolchain, false)
    } else {
        load_toml_workspace(&dir)?
    };
    // `parseExeTargetSpec`: `exe` or `pkg/exe`, an executable target (Lake reports anything else).
    let is_exe = match spec.split_once('/') {
        Some((pkg, e)) => ws.packages.iter().any(|p| {
            p.base_name.to_string() == pkg
                && p.config.lean_exes.iter().any(|x| x.name.to_string() == e)
        }),
        None => ws.packages.iter().any(|p| {
            p.config
                .lean_exes
                .iter()
                .any(|x| x.name.to_string() == *spec)
        }),
    };
    if !is_exe {
        return Err(format!("exe: {spec} is not an executable target").into());
    }
    let vars = augmented_env(Some(&ws)).ok_or("exe: environment")?;
    if !inv.opts.no_build {
        super::cdn::fill_workspace(&ws, &toolchain);
    }
    let plan =
        Plan::new(ws, toolchain, std::slice::from_ref(spec)).map_err(|e| format!("plan: {e}"))?;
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

/// The toolchain of slean's `lake`: the Lean installed next to it (Lake's co-located install),
/// unless `LEAN_SYSROOT` names one.
fn lake_toolchain(dir: &std::path::Path) -> Result<Toolchain, String> {
    match lake_sysroot() {
        Some(sysroot) => toolchain_at(sysroot).map_err(|e| format!("toolchain: {e}")),
        None => Toolchain::detect(dir).map_err(|e| format!("toolchain: {e}")),
    }
}

/// The sysroot of [`lake_toolchain`]: `LEAN_SYSROOT`, else the directory above this executable's.
fn lake_sysroot() -> Option<PathBuf> {
    if let Some(s) = std::env::var_os("LEAN_SYSROOT") {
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

/// [`Toolchain::at_sysroot`], remembered while the sysroot's `lean` keeps its stamp: a warm
/// daemon runs `lean --version` (most of a no-op's time) once, not for every request (spec 030
/// FR19).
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

/// Whether Lake's artifact cache can change what this build does: written by it
/// (`LAKE_ARTIFACT_CACHE` true), or holding artifacts Lake would restore instead of building
/// (it reads the cache by default, `Package.isArtifactCacheReadable`). The cache is Lake's
/// `lakeCache`: `LAKE_CACHE_DIR` (empty: the workspace's `.lake/cache`), else the toolchain's
/// directory under elan, else the system cache's `lake`, else the workspace's.
fn artifact_cache_in_use(root: &std::path::Path, scopes: Option<&[String]>) -> bool {
    artifact_cache_in_use_with(root, scopes, &env_var)
}

/// The cache scopes of `ws`'s packages (`Package.cacheScope`: each one's name, unescaped), under
/// which Lake's cache holds a package's input-to-output mappings.
fn cache_scopes(ws: &Workspace) -> Vec<String> {
    ws.packages
        .iter()
        .map(|p| super::workspace::display_unescaped(&p.base_name))
        .collect()
}

/// [`artifact_cache_in_use`] with `env` as the environment. With the workspace's `scopes`, only
/// mappings under them count: Lake looks up a stale artifact's input hash under its package's scope
/// alone (`Cache.outputsFile scope inputHash`, `getArtifacts?`), so another project's entries
/// (a package with `enableArtifactCache` built on the same machine) restore nothing here; without
/// them, any artifact does.
fn artifact_cache_in_use_with(
    root: &std::path::Path,
    scopes: Option<&[String]>,
    env_var: &dyn Fn(&str) -> Option<String>,
) -> bool {
    if env_var("LAKE_ARTIFACT_CACHE")
        .as_deref()
        .and_then(env_to_bool)
        == Some(true)
    {
        return true;
    }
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
    dirs.iter().any(|d| match scopes {
        Some(scopes) => scopes.iter().any(|s| non_empty(d.join("outputs").join(s))),
        None => non_empty(d.join("artifacts")),
    })
}

/// Loads the workspace at `dir` when every package is configured by `lakefile.toml`: the
/// workspace, its toolchain, and whether the manifest is missing (to create, as Lake does).
fn load_toml_workspace(dir: &std::path::Path) -> Result<(Workspace, Toolchain, bool), Delegated> {
    if dir.join("lakefile.lean").exists() || !dir.join("lakefile.toml").is_file() {
        return Err("lakefile.lean".into());
    }
    let manifest_missing = !dir.join("lake-manifest.json").is_file();
    // Every package must be configured by `lakefile.toml`: checked from the manifest before
    // loading, since loading a `lakefile.lean` would elaborate it (and write its `.olean`).
    if !manifest_missing && !all_packages_toml(dir) {
        return Err("dependency lakefile.lean".into());
    }
    let toolchain = lake_toolchain(dir)?;
    let ws = Workspace::load(dir, &toolchain.lake).map_err(|e| format!("workspace: {e}"))?;
    if artifact_cache_in_use(dir, Some(&cache_scopes(&ws))) {
        return Err("artifact cache".into());
    }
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
/// `get_config?`, its `.olean`), which Lake's describing child does with the same arguments
/// (FR14); a `lakefile.toml` reads neither.
fn unhandled_option(other: &[String]) -> Option<&str> {
    let mut rest = other.iter();
    while let Some(o) = rest.next() {
        match o.as_str() {
            "-R" | "--reconfigure" => {}
            "-K" => {
                rest.next()?;
            }
            o => return Some(o),
        }
    }
    None
}

fn setup_file(inv: &mut Invocation, args: &[String]) -> Result<i32, Delegated> {
    inv.process_options().map_err(|_| "arguments")?;
    if !inv.opts.other.is_empty() {
        return Err(format!("option {}", inv.opts.other[0]).into());
    }
    if inv.opts.wants_help || inv.opts.json || inv.opts.config_file.is_some() {
        return Err("option -h/-J/-f".into());
    }
    // Verbose adds `file identified as module` and every job; a terminal gets ANSI progress.
    if inv.opts.verbose {
        return Err("option -v".into());
    }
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
    if std::env::var_os("LAKE_INVALID_CONFIG").is_some() {
        return Err("LAKE_INVALID_CONFIG".into());
    }
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    if needs_lake_loader(&dir) {
        // Lake reads the header (and stdin) itself.
        return setup_file_through_lake(inv, args, &file);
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
                    });
                }
            }
        }
        Some(h) => Some(header_json(h).ok_or("header JSON")?),
    };
    let relay = |why: String| Delegated {
        why,
        args: relayed.clone(),
    };
    run_setup_file(&dir, &file, header, inv, args).map_err(|d| relay(d.why))
}

/// [`setup_file`] once its arguments and header are read.
fn run_setup_file(
    dir: &std::path::Path,
    file: &str,
    header: Option<super::header::Header>,
    inv: &Invocation,
    args: &[String],
) -> Result<i32, Delegated> {
    // `realConfigFile`: without a configuration, exit silently with `noConfigFileCode`.
    let config = dir.join("lakefile.toml");
    if !config.is_file() {
        log_native(args);
        return Ok(2);
    }
    // `resolvePath`: the file's real path, relative to the working directory.
    let path = std::fs::canonicalize(file).unwrap_or_else(|_| PathBuf::from(file));
    let toolchain = lake_toolchain(dir)?;
    if std::fs::canonicalize(&config).ok().as_ref() == Some(&path) {
        // The configuration itself: Lake's shared library as its plugin
        // (`LakeInstall.ofLean`, Lake being co-located with Lean).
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
        return Ok(0);
    }
    let header = match header {
        Some(h) => h,
        None => file_header(&path)?,
    };
    let (ws, toolchain, manifest_missing) = load_toml_workspace(dir)?;
    let (plan, edited) = prepare_setup(ws, toolchain, path, header)?;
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
    header: super::header::Header,
) -> Result<(Plan, super::build::EditedFile), Delegated> {
    let module = super::build::find_module_by_src(&ws, &path);
    let core_lib = toolchain.sysroot.join("lib").join("lean");
    let mut roots = Vec::new();
    for imp in &header.imports {
        match ws.find_modules(&imp.module).as_slice() {
            [] => {
                // Lean's own modules need no build; anything else is Lake's error to report.
                let olean = imp
                    .module
                    .to_string()
                    .split('.')
                    .fold(core_lib.clone(), |p, c| p.join(c))
                    .with_extension("olean");
                if !olean.is_file() {
                    return Err(format!("unknown import {}", imp.module).into());
                }
            }
            [(pi, li)] => roots.push((*pi, *li, imp.module.clone())),
            _ => return Err("import provided by several packages".into()),
        }
    }
    let mut plan = Plan::from_roots(ws, toolchain, roots).map_err(|e| format!("plan: {e}"))?;
    // The `setup-file` job itself.
    plan.lake_targets = 1;
    let edited = super::build::EditedFile {
        file: path,
        header,
        module,
    };
    Ok((plan, edited))
}

/// Builds the imports of `edited` and prints its setup, as `lake setup-file` does: its exit code.
fn build_setup(plan: &Plan, edited: &super::build::EditedFile, inv: &Invocation) -> i32 {
    let opts = BuildOptions {
        jobs: std::thread::available_parallelism().map_or(4, |n| n.get()),
        rehash: inv.opts.rehash,
        no_build: inv.opts.no_build,
        verbose: false,
        quiet: inv.opts.quiet,
        dry_run: false,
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
    if artifact_cache_in_use(&d.root, Some(&cache_scopes(&ws))) {
        return Err("artifact cache".into());
    }
    Ok((ws, toolchain))
}

/// Lake's probes of the plan's libraries whose `extraDep` only Lake evaluates (spec 031 FR20),
/// through `probe` (the child's files, or the warm daemon's Lake in-process), applied to the plan;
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

/// A child Lake ran the command (`why` names the reason): logged as delegated.
fn ran_through_lake(why: &str, args: &[String], code: i32) -> Result<i32, Delegated> {
    log_line(&format!(
        "delegated (lake loader: {why}): lake {}",
        args.join(" ")
    ));
    Ok(code)
}

/// `lake build` of a workspace that needs Lake's loader (spec 031 FR14): Lake loads it in a child
/// and describes it, unless its description is recorded and up to date (FR26); slean builds when
/// it plans the described workspace, else Lake runs the command (the one it already loaded).
fn build_through_lake(inv: &Invocation, args: &[String]) -> Result<i32, Delegated> {
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    // The record holds what a plain load reads (FR26): an option that changes what Lake loads
    // (`-K`, `-R`, `--packages`, `-f`, ...) always loads through the child.
    let plain_load = inv.opts.other.is_empty() && inv.opts.config_file.is_none();
    let offered = match lake_sysroot().filter(|_| plain_load) {
        Some(sysroot) => super::offer::offer_cached(args, &dir, &sysroot),
        None => super::offer::offer(args),
    };
    let mut pending = match offered? {
        super::offer::Offer::Ran(code) => return ran_through_lake("not described", args, code),
        super::offer::Offer::Described(p) => p,
    };
    let planned = described_workspace(&pending.description)
        .and_then(|(ws, tc)| {
            if !inv.opts.no_build {
                super::cdn::fill_workspace(&ws, &tc);
            }
            Plan::new(ws, tc, &inv.args).map_err(|e| format!("plan: {e}"))
        })
        .and_then(|mut plan| {
            probe_plan(&mut plan, &mut |libs| pending.probe(libs))?;
            Ok(plan)
        });
    let plan = match planned {
        Ok(plan) => plan,
        Err(why) => return ran_through_lake(&why, args, pending.lake_runs()),
    };
    if let Err(code) = pending.native() {
        return ran_through_lake("lake exited", args, code);
    }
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
    let mut pending = match super::offer::offer(args)? {
        super::offer::Offer::Ran(code) => return ran_through_lake("not described", args, code),
        super::offer::Offer::Described(p) => p,
    };
    let path = std::fs::canonicalize(file).unwrap_or_else(|_| PathBuf::from(file));
    let header = match &pending.description.header {
        None => file_header(&path).map_err(|d| d.why),
        Some(h) => header_json(&h.to_string()).ok_or_else(|| "header JSON".to_string()),
    };
    let prepared = header.and_then(|h| {
        let (ws, tc) = described_workspace(&pending.description)?;
        let (mut plan, edited) = prepare_setup(ws, tc, path, h).map_err(|d| d.why)?;
        probe_plan(&mut plan, &mut |libs| pending.probe(libs))?;
        Ok((plan, edited))
    });
    let (plan, edited) = match prepared {
        Ok(p) => p,
        Err(why) => return ran_through_lake(&why, args, pending.lake_runs()),
    };
    if let Err(code) = pending.native() {
        return ran_through_lake("lake exited", args, code);
    }
    log_native(args);
    Ok(build_setup(&plan, &edited, inv))
}

/// What Lake does on a workspace's first load when the root requires nothing
/// (`Workspace.updateAndMaterialize`, Lake.Load.Resolve): it reports the missing manifest and the
/// toolchain check (`updateToolchain`: with no dependencies, the root's `lean-toolchain` is the
/// only candidate), then writes the manifest (`Manifest.save`: `Json.pretty`, whose objects list
/// their keys in reverse order, and a newline). Roots with requirements, and names or paths that
/// JSON or `Name.toString` would escape, are left to Lake.
fn create_manifest(dir: &std::path::Path, root: &super::workspace::Package) -> Result<(), String> {
    let cfg = &root.config;
    if !cfg.requires.is_empty() {
        return Err("no manifest".into());
    }
    let simple = |s: &str| {
        let mut c = s.chars();
        c.next()
            .is_some_and(|f| f.is_ascii_alphabetic() || f == '_')
            && c.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
    };
    let name = root.base_name.to_string();
    // `Name.toString` (the manifest's name, and the info line's `prettyName`) escapes other names.
    if !name.split('.').all(simple) {
        return Err("no manifest: the name needs escaping".into());
    }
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
    eprintln!("info: {name}: no previous manifest, creating one from scratch");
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
fn lean_toolchain() -> String {
    let v = if slean_version::HAS_TOOLCHAIN_V_PREFIX {
        "v"
    } else {
        ""
    };
    format!("leanprover/lean4:{v}{}", slean_version::LEAN_RELEASE_STR)
}

/// `Lean.githash` of the Lean release slean implements.
const LEAN_GITHASH: &str = slean_version::LEAN_GITHASH;

fn env_var(k: &str) -> Option<String> {
    std::env::var(k).ok()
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
/// its `lean` (Lake's joint home), in a directory without a configuration or a `lakefile.toml`
/// workspace with a manifest whose packages all use `lakefile.toml`.
fn lake_env(inv: &Invocation) -> Option<i32> {
    let exe = std::env::current_exe().ok()?;
    let bin = exe.parent()?;
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    let ws = if dir.join("lakefile.toml").exists() || dir.join("lakefile.lean").exists() {
        if dir.join("lakefile.lean").exists()
            || !dir.join("lake-manifest.json").is_file()
            || !all_packages_toml(&dir)
        {
            return None;
        }
        Some(Workspace::load(&dir, &bin.join("lake")).ok()?)
    } else {
        None
    };
    let vars = augmented_env(ws.as_ref())?;
    let mut args = vec!["env".to_string()];
    args.extend(inv.args.iter().cloned());
    log_native(&args);
    if let Some((cmd, rest)) = inv.args.split_first() {
        return Some(spawn_with_env(cmd, rest, &vars));
    }
    let mut out = String::new();
    for (k, v) in &vars {
        out.push_str(&format!("{k}={}\n", v.as_deref().unwrap_or("")));
    }
    use std::io::Write;
    let _ = std::io::stdout().lock().write_all(out.as_bytes());
    Some(0)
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

/// Lake's augmented environment for `ws` (none outside a workspace): `Lake.Env.vars`, what
/// `lake env` prints and every command Lake runs gets; `None` when Lake must compute it (an
/// overridden `lean`, a package URL map, a bootstrap root, no `lean` beside this `lake`).
fn augmented_env(ws: Option<&Workspace>) -> Option<Vec<(&'static str, Option<String>)>> {
    let exe = std::env::current_exe().ok()?;
    let bin = exe.parent()?;
    let lean_bin = if cfg!(windows) { "lean.exe" } else { "lean" };
    if !bin.join(lean_bin).exists()
        || env_var("LAKE_OVERRIDE_LEAN")
            .as_deref()
            .and_then(env_to_bool)
            .unwrap_or(false)
        // Lake parses it (and reports invalid JSON its way).
        || env_var("LAKE_PKG_URL_MAP").is_some()
    {
        return None;
    }
    let sys = path_str(bin.parent()?);
    // A bootstrap root (Lean's own) takes its cache from elsewhere; Lake reports it.
    if ws.is_some_and(|w| w.root().config.bootstrap) {
        return None;
    }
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
    // `LeanInstall.get`: `ar` and `cc` (`leanCc?` is set only for a custom compiler).
    let ar = env_var("LEAN_AR").unwrap_or_else(|| {
        let a = join_rel(&bin_dir, "llvm-ar");
        if std::path::Path::new(&a).exists() {
            a
        } else {
            env_var("AR").unwrap_or_else(|| "ar".into())
        }
    });
    let lean_cc = match env_var("LEAN_CC") {
        Some(cc) => Some(cc),
        None if std::path::Path::new(&join_rel(&bin_dir, "clang")).exists() => None,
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
        ("LAKE_PKG_URL_MAP", Some("{}".into())),
        (
            "LAKE_NO_CACHE",
            Some(
                env_var("LAKE_NO_CACHE")
                    .as_deref()
                    .and_then(env_to_bool)
                    .unwrap_or(false)
                    .to_string(),
            ),
        ),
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
        ("LEAN", Some(join_rel(&bin_dir, "lean"))),
        ("LEAN_SYSROOT", Some(sys.clone())),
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
        Some(r) => (
            Some(
                lake_cache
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
    path.push(bin_dir.clone());
    path.extend(search_path("PATH"));
    let mut shared = vec![lean_lib_dir, join_rel(&sys, "lib")];
    shared.extend(ws_shared);
    shared.extend(search_path("LD_LIBRARY_PATH"));
    let githash = env_var("LEAN_GITHASH")
        .filter(|g| !g.is_empty())
        .unwrap_or_else(|| LEAN_GITHASH.into());
    let bootstrap = root.is_some_and(|r| r.config.bootstrap);
    vars.push(("LAKE_CACHE_DIR", cache_dir));
    vars.push(("LAKE_ARTIFACT_CACHE", artifact_cache));
    vars.push(("LAKE_RESTORE_ARTIFACTS", restore_artifacts));
    vars.push(("LEAN_PATH", Some(lean_path.join(":"))));
    vars.push(("LEAN_SRC_PATH", Some(src_path.join(":"))));
    vars.push(("LEAN_GITHASH", if bootstrap { None } else { Some(githash) }));
    vars.push(("PATH", Some(path.join(":"))));
    vars.push(("LD_LIBRARY_PATH", Some(shared.join(":"))));
    Some(vars)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 030 FR19: a `lake build` goes to the warm daemon only for a workspace whose loading
    /// fetches nothing and writes no manifest: configured (by `lakefile.lean` or `lakefile.toml`),
    /// every package of its manifest present, the manifest there, Lake's artifact cache unused.
    #[test]
    fn the_lake_daemon_takes_present_workspaces() {
        let d = std::env::temp_dir().join(format!("slean-lake-routable-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("dep")).unwrap();
        let env = |_: &str| -> Option<String> { None };
        let present = || workspace_present_with(&d, &env);
        assert_eq!(present(), Err("no configuration file".into()));
        std::fs::write(d.join("lakefile.toml"), "name = \"a\"\n").unwrap();
        assert_eq!(present(), Err("no manifest".into()));
        let manifest = r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep", "dir": "dep", "inherited": false, "scope": "", "manifestFile": "lake-manifest.json", "configFile": "lakefile.toml"}]}"#;
        std::fs::write(d.join("lake-manifest.json"), manifest).unwrap();
        assert_eq!(present(), Err("a dependency is missing".into()));
        std::fs::write(d.join("dep/lakefile.lean"), "").unwrap();
        assert_eq!(present(), Ok(()));
        std::fs::remove_file(d.join("dep/lakefile.lean")).unwrap();
        std::fs::write(d.join("dep/lakefile.toml"), "name = \"dep\"\n").unwrap();
        assert_eq!(present(), Ok(()));
        std::fs::create_dir_all(d.join(".lake/cache/artifacts")).unwrap();
        std::fs::write(d.join(".lake/cache/artifacts/a"), "").unwrap();
        assert_eq!(present(), Err("artifact cache".into()));
        std::fs::remove_dir_all(d.join(".lake/cache")).unwrap();
        std::fs::remove_file(d.join("lakefile.toml")).unwrap();
        std::fs::write(d.join("lakefile.lean"), "").unwrap();
        assert_eq!(present(), Ok(()));
        // Not a build, or the child of an offer.
        let args = |a: &[&str]| a.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(daemon_routable(&args(&["env"])), Err("not a build".into()));
        assert!(daemon_routable(&args(&["--slean-describe=/d", "build"])).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }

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
    /// elaboration, which Lake's describing child does); any other unhandled option is not.
    #[test]
    fn config_options_are_native() {
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        assert_eq!(unhandled_option(&s(&[])), None);
        assert_eq!(
            unhandled_option(&s(&["-R", "-K", "env=dev", "--reconfigure"])),
            None
        );
        assert_eq!(unhandled_option(&s(&["-K", "a=b", "--old"])), Some("--old"));
        assert_eq!(unhandled_option(&s(&["-U"])), Some("-U"));
    }

    /// spec 031 FR15: Lake's artifact cache, when it is written (`LAKE_ARTIFACT_CACHE`) or holds
    /// what Lake would restore in the cache it reads (`LAKE_CACHE_DIR`, empty for the workspace's
    /// own): mappings under a workspace package's scope, or any artifact without the scopes; sends
    /// the build to Lake (tests/lake/tests/ltar).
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
        assert!(!artifact_cache_in_use_with(&root, None, &local));
        assert!(artifact_cache_in_use_with(
            &root,
            None,
            &env(&[("LAKE_CACHE_DIR", ""), ("LAKE_ARTIFACT_CACHE", "true")])
        ));
        let arts = root.join(".lake/cache/artifacts");
        std::fs::create_dir_all(&arts).unwrap();
        // An empty artifact directory holds nothing to restore.
        assert!(!artifact_cache_in_use_with(&root, None, &local));
        std::fs::write(arts.join("0123.olean"), "x").unwrap();
        assert!(artifact_cache_in_use_with(&root, None, &local));
        // spec 031 FR15: with the workspace's scopes, only their mappings count (Lake looks a
        // stale artifact up under its package's scope alone): another project's leave it native.
        let scopes = ["root".to_string(), "dep".to_string()];
        let outputs = root.join(".lake/cache/outputs");
        std::fs::create_dir_all(outputs.join("other")).unwrap();
        std::fs::write(outputs.join("other/12ab.json"), "{}").unwrap();
        assert!(!artifact_cache_in_use_with(&root, Some(&scopes), &local));
        std::fs::create_dir_all(outputs.join("dep")).unwrap();
        assert!(
            !artifact_cache_in_use_with(&root, Some(&scopes), &local),
            "an empty scope"
        );
        std::fs::write(outputs.join("dep/34cd.json"), "{}").unwrap();
        assert!(artifact_cache_in_use_with(&root, Some(&scopes), &local));
        assert!(artifact_cache_in_use_with(
            &root,
            Some(&scopes[..1]),
            &env(&[("LAKE_CACHE_DIR", ""), ("LAKE_ARTIFACT_CACHE", "true")])
        ));
        let _ = std::fs::remove_dir_all(&root);
    }
}
