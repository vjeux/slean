//! `slean build` and `slean setup-file`: the command-line entry points.

use crate::lake::build::{BuildOptions, EditedFile, Plan, Toolchain, find_module_by_src};
use crate::lake::config::{find_config_file, string_to_name};
use crate::lake::header::{Header, Import, parse_header};
use crate::lake::workspace::Workspace;
use std::path::{Path, PathBuf};
use std::time::Instant;

const USAGE: &str = "usage: slean build [<target>...] [options]

Builds Lake targets (libraries `Lib`, `pkg/Lib`, packages `@pkg`, modules `+Mod`) with Lake's
traces, so that `lake build` and `slean build` agree on what is up to date. Without targets,
builds the root package's default targets.

options:
  -d, --dir <dir>   the workspace (default: the current directory)
  -j <n>            parallel jobs (default: the number of cores)
  -H, --rehash      rehash outputs instead of trusting `.hash` files
  --no-build        fail if anything is out of date
  --aot             compile the packages' modules to native code (slean-ir, Cranelift) into
                    `<root>/.lake/build/slean/lib<root>.slean.so` (`.dylib` on macOS) now, and wait for it; without
                    it, unless SLEAN_OFF=aot, the library is updated in the background after the
                    build (its log: `aot.log` beside it). slean loads it while every imported
                    module's IR is unchanged
  --dry-run         compute every module's trace and compare it with its `.trace` file,
                    without building or writing anything
  -v, --verbose     print every module's depHash
  --hash-file <file>...  print Lake's content hash of each file, as in its `.hash` files
  --critical-path   print the longest chain of modules by expected build time (from the
                    previous build's times), without building
  -h, --help        this message";

/// What `lake build` would run at once (spec 031 FR37: `LEAN_NUM_THREADS`, else the machine's
/// parallelism).
fn default_jobs() -> usize {
    std::env::var("LEAN_NUM_THREADS")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|n| *n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
}

/// `Lake.reportResult`'s list of failed jobs: the modules whose job logged an error.
pub fn lake_failures(report: &crate::lake::build::BuildReport) -> String {
    let mut out = String::from("Some required targets logged failures:\n");
    for f in &report.logged_failures {
        out.push_str(&format!("- {f}\n"));
    }
    out
}

/// `Lake.reportResult`: Lake's summary of a build reported with `lake_output`, and its exit code.
pub fn lake_summary(
    plan: &Plan,
    opts: &BuildOptions,
    report: &crate::lake::build::BuildReport,
) -> i32 {
    if !report.ok() {
        crate::lake::build::lake_write(opts, &lake_failures(report));
        // `finalizeBuild`: `--no-build` exits with `noBuildCode` once a job wanted a rebuild;
        // otherwise the build throws and Lake's CLI reports it.
        if opts.no_build {
            return 3;
        }
        eprintln!("error: build failed");
        return 1;
    }
    // `BuildConfig.showProgress`: off when quiet (no success summary).
    if opts.quiet {
        return 0;
    }
    let n = plan.lake_job_count();
    let jobs = if n == 1 {
        "1 job".to_string()
    } else {
        format!("{n} jobs")
    };
    if n == 0 {
        println!("Nothing to build.");
    } else if opts.no_build {
        println!("All targets up-to-date ({jobs}).");
    } else {
        println!("Build completed successfully ({jobs}).");
    }
    0
}

/// Runs `slean build` with the arguments after `build`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut dir = PathBuf::from(".");
    let mut targets = Vec::new();
    let mut critical_path = false;
    // spec 015 FR4: the AOT library is built unless `SLEAN_OFF=aot`.
    let mut aot = crate::aot::aot_enabled();
    // `--aot`: build it now and wait; otherwise in the background (spec 015 FR7).
    let mut aot_now = false;
    let mut aot_update: Option<u64> = None;
    let mut opts = BuildOptions {
        old: false,
        jobs: default_jobs(),
        rehash: false,
        no_build: false,
        verbose: false,
        quiet: false,
        dry_run: false,
        silent: false,
        lake_output: false,
        lake_stderr: false,
        ansi: false,
        fail_lv: 3,
        out_lv: None,
        runner: None,
    };
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return 0;
            }
            "-d" | "--dir" => match it.next() {
                Some(d) => dir = PathBuf::from(d),
                None => return usage_error("missing argument to --dir"),
            },
            "-j" => match it.next().and_then(|n| n.parse().ok()) {
                Some(n) => opts.jobs = n,
                None => return usage_error("-j expects a number"),
            },
            "-H" | "--rehash" => opts.rehash = true,
            "--critical-path" => critical_path = true,
            "--hash-file" => {
                // Lake's content hash of a file, as in its `.hash` files (for comparing
                // artifacts with another build's).
                for f in it.by_ref() {
                    match std::fs::read(f) {
                        Ok(b) => println!("{} {f}", crate::lake::hash::Hash::of_bytes(&b)),
                        Err(e) => return fail(&format!("{f}: {e}")),
                    }
                }
                return 0;
            }
            "--no-build" => opts.no_build = true,
            "--dry-run" => opts.dry_run = true,
            "--aot" => {
                aot = true;
                aot_now = true;
            }
            "--aot-update" => match it.next().and_then(|g| g.parse().ok()) {
                Some(g) => aot_update = Some(g),
                None => return usage_error("--aot-update expects a generation"),
            },
            "--lake-output" => opts.lake_output = true,
            "-v" | "--verbose" => opts.verbose = true,
            s if s.starts_with('-') => return usage_error(&format!("unknown option '{s}'")),
            t => targets.push(t.to_string()),
        }
    }
    let start = Instant::now();
    let toolchain = match Toolchain::detect(&dir) {
        Ok(t) => t,
        Err(e) => return fail(&e),
    };
    let ws = match Workspace::load(&dir, &toolchain.lake) {
        Ok(ws) => ws,
        Err(e) => return fail(&e.0),
    };
    let plan = match Plan::new(ws, toolchain, &targets) {
        Ok(p) => p,
        Err(e) => return fail(&e),
    };
    let loaded = start.elapsed();
    if let Some(generation) = aot_update {
        return run_update(&plan, opts.jobs, generation);
    }
    if critical_path {
        let (len, sum, chain) = plan.critical_path_report();
        println!(
            "critical path {:.1} s over {} modules; all modules {:.1} s ({:.1} s on {} jobs)",
            len as f64 / 1000.0,
            chain.len(),
            sum as f64 / 1000.0,
            sum as f64 / 1000.0 / opts.jobs as f64,
            opts.jobs
        );
        for (n, ms) in chain {
            println!("  {:8.1} s  {n}", ms as f64 / 1000.0);
        }
        return 0;
    }
    let report = plan.build(&opts);
    if opts.verbose {
        let mut hs = report.dep_hashes.clone();
        hs.sort_by_key(|a| a.0.to_string());
        for (n, h) in hs {
            println!("{h} {n}");
        }
    }
    let total = start.elapsed();
    // spec 038 FR7: before the summary, for `lake build` (its Lake output) as for `slean build`: the
    // `lake build` of a project returned before it, and its library directories got no archive.
    if report.ok() && report.built > 0 && !opts.dry_run && !opts.no_build {
        refresh_region_archives(&plan);
    }
    if opts.lake_output {
        return lake_summary(&plan, &opts, &report);
    }
    eprintln!(
        "{} modules: {} up to date, {} built, {} failed ({:.3} s, {:.3} s loading the workspace)",
        report.modules,
        report.up_to_date,
        report.built,
        report.failed.len(),
        total.as_secs_f64(),
        loaded.as_secs_f64()
    );
    if !report.ok() {
        eprintln!("error: build failed");
        return 1;
    }
    if aot && !aot_now && !opts.dry_run && !opts.no_build {
        if let Err(e) = crate::aot::spawn_update(&plan, &dir, opts.jobs, &targets) {
            eprintln!("warning: aot: {e}");
        }
        return 0;
    }
    if aot && !opts.dry_run && !opts.no_build {
        let t = Instant::now();
        match crate::aot::build(&plan, opts.jobs) {
            Ok(r) => eprintln!(
                "aot: {} modules, {} compiled; {} {} ({:.1} s)",
                r.modules,
                r.compiled,
                r.lib.display(),
                if r.linked { "linked" } else { "up to date" },
                t.elapsed().as_secs_f64()
            ),
            Err(e) => {
                eprintln!("error: aot: {e}");
                return 1;
            }
        }
    }
    0
}

/// Refreshes the region archive of every library directory the plan builds into (slean-olean's
/// `archive::refresh`, which only writes where copies share blocks or with
/// `SLEAN_TUNE=region-archives=build`, and touches no `.olean` or trace): a failure is reported and
/// the build still succeeds.
pub(crate) fn refresh_region_archives(plan: &Plan) {
    let mut dirs: Vec<PathBuf> = plan
        .modules
        .iter()
        .map(|m| plan.ws.packages[m.pkg].lean_lib_dir())
        .collect();
    dirs.sort();
    dirs.dedup();
    for d in dirs {
        if let Err(e) = slean_olean::archive::refresh(&d, slean_olean::archive::Policy::WhenCheap) {
            eprintln!("warning: region archive of {}: {e}", d.display());
        }
    }
}

fn usage_error(msg: &str) -> i32 {
    eprintln!("slean build: {msg}\n\n{USAGE}");
    2
}

fn fail(msg: &str) -> i32 {
    eprintln!("error: {msg}");
    1
}

/// `slean serve [<args>...]`: `lake serve` with slean as `LAKE`, so the Lean language server's
/// file workers build imports with `slean setup-file`. Starts the reference `lean --server` with
/// the workspace's environment (`Workspace.augmentedEnvVars`).
pub fn serve(args: &[String]) -> i32 {
    let dir = PathBuf::from(".");
    let toolchain = match Toolchain::detect(&dir) {
        Ok(t) => t,
        Err(e) => return fail(&e),
    };
    let mut cmd = std::process::Command::new(&toolchain.lean);
    cmd.arg("--server").args(args);
    let sysroot_lib = toolchain.sysroot.join("lib").join("lean");
    if let Ok(exe) = std::env::current_exe() {
        cmd.env("LAKE", exe);
    }
    cmd.env("LEAN", &toolchain.lean)
        .env("LEAN_SYSROOT", &toolchain.sysroot)
        .env("LEAN_GITHASH", &toolchain.githash);
    match Workspace::load(&dir, &toolchain.lake) {
        Ok(ws) => {
            let join = |ps: Vec<PathBuf>| {
                std::env::join_paths(ps)
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_default()
            };
            let mut lean_path = ws.lean_path();
            lean_path.push(sysroot_lib.clone());
            let mut src_path = Vec::new();
            for p in &ws.packages {
                for l in p.config.lean_libs.iter().rev() {
                    src_path.push(p.lib_src_dir(l));
                }
            }
            src_path.push(toolchain.sysroot.join("src").join("lean"));
            cmd.env("LEAN_PATH", join(lean_path))
                .env("LEAN_SRC_PATH", join(src_path));
        }
        Err(e) => {
            eprintln!(
                "warning: package configuration has errors, falling back to plain `lean --server`\n{}",
                e.0
            );
            cmd.env("LAKE_INVALID_CONFIG", e.0);
        }
    }
    match cmd.status() {
        Ok(s) => s.code().unwrap_or(1),
        Err(e) => fail(&format!("running {}: {e}", toolchain.lean.display())),
    }
}

/// Parses a `Lean.ModuleHeader` as JSON (what the Lean server sends to `setup-file` on stdin).
pub fn parse_header_json(s: &str) -> Option<Header> {
    let v: serde_json::Value = serde_json::from_str(s.trim()).ok()?;
    let imports = v
        .get("imports")?
        .as_array()?
        .iter()
        .map(|i| {
            Some(Import {
                module: string_to_name(i.get("module")?.as_str()?),
                import_all: i
                    .get("importAll")
                    .and_then(|b| b.as_bool())
                    .unwrap_or(false),
                is_exported: i
                    .get("isExported")
                    .and_then(|b| b.as_bool())
                    .unwrap_or(true),
                is_meta: i.get("isMeta").and_then(|b| b.as_bool()).unwrap_or(false),
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Header {
        imports,
        is_module: v.get("isModule")?.as_bool()?,
    })
}

/// `lake setup-file` (`lake/Lake/CLI/Serve.lean`) for the workspace at `dir`: builds the imports
/// of `file` (with `header`, or the file's own) and returns its `ModuleSetup`. Errors carry Lake's
/// exit code: 1 for a failure, 2 when `dir` has no Lake configuration, 3 when imports are out of
/// date and `no_build` is set.
pub fn setup_file_in(
    dir: &Path,
    file: &Path,
    header: Option<Header>,
    no_build: bool,
) -> Result<serde_json::Value, (i32, String)> {
    let config_file = find_config_file(dir, None).ok_or((2, String::new()))?;
    let toolchain = Toolchain::detect(dir).map_err(|e| (1, e))?;
    let path = std::fs::canonicalize(dir.join(file)).unwrap_or(file.to_path_buf());
    if std::fs::canonicalize(&config_file).ok().as_ref() == Some(&path) {
        let lake_lib = toolchain
            .sysroot
            .join("lib")
            .join("lean")
            .join(format!("libLake_shared{}", std::env::consts::DLL_SUFFIX));
        return Ok(
            serde_json::json!({"name": "lakefile", "isModule": false, "importArts": {},
            "dynlibs": [], "plugins": [{"path": lake_lib.display().to_string()}], "options": {}}),
        );
    }
    let header = match header {
        Some(h) => h,
        None => {
            let text = std::fs::read_to_string(&path)
                .map_err(|e| (1, format!("{}: {e}", path.display())))?;
            parse_header(&text).map_err(|e| {
                (
                    1,
                    format!("{}:{}:{}: {}", file.display(), e.line, e.column, e.message),
                )
            })?
        }
    };
    let ws = Workspace::load(dir, &toolchain.lake)
        .map_err(|e| (1, format!("{}\nFailed to load the Lake workspace.", e.0)))?;
    let module = find_module_by_src(&ws, &path);
    let roots = header
        .imports
        .iter()
        .filter_map(|imp| {
            ws.find_modules(&imp.module)
                .first()
                .map(|&(pi, li)| (pi, li, imp.module.clone()))
        })
        .collect();
    let plan = Plan::from_roots(ws, toolchain, roots).map_err(|e| (1, e))?;
    let opts = BuildOptions {
        old: false,
        jobs: default_jobs(),
        rehash: false,
        no_build,
        verbose: false,
        quiet: false,
        dry_run: false,
        silent: false,
        lake_output: false,
        lake_stderr: false,
        ansi: false,
        fail_lv: 3,
        out_lv: None,
        runner: None,
    };
    let edited = EditedFile {
        given: path.to_string_lossy().into_owned(),
        file: path,
        header,
        module,
    };
    let mut setup = None;
    let report = plan.build_for(&opts, Some(&edited), &mut setup);
    if !report.ok() {
        return Err(if no_build {
            (3, String::new())
        } else {
            (1, "Failed to build module dependencies.".into())
        });
    }
    setup
        .unwrap_or_else(|| Err("no setup computed".into()))
        .map_err(|e| (1, e))
}

/// `slean setup-file <file> [-] [--no-build] [--no-cache]`: what the Lean server's file worker
/// runs (as `$LAKE setup-file`, `src/Lean/Server/FileWorker/SetupFile.lean`) to build a file's
/// imports and get its `ModuleSetup`. With `-`, the file's header comes as JSON on stdin. Exit
/// codes follow Lake: 0 success (the setup on stdout), 1 error, 2 no Lake configuration in the
/// current directory, 3 imports out of date with `--no-build`.
pub fn setup_file(args: &[String]) -> i32 {
    let mut file = None;
    let mut header_from_stdin = false;
    let mut no_build = false;
    for a in args {
        match a.as_str() {
            "-" => header_from_stdin = true,
            "--no-build" => no_build = true,
            "--no-cache" => {}
            f => file = Some(PathBuf::from(f)),
        }
    }
    let Some(file) = file else {
        eprintln!("usage: slean setup-file <file> [-] [--no-build] [--no-cache]");
        return 1;
    };
    let header = if header_from_stdin {
        let mut s = String::new();
        if let Err(e) = std::io::Read::read_to_string(&mut std::io::stdin(), &mut s) {
            return fail(&format!("reading the header from stdin: {e}"));
        }
        match parse_header_json(&s) {
            Some(h) => Some(h),
            None => return fail(&format!("invalid module header on stdin: {s}")),
        }
    } else {
        None
    };
    match setup_file_in(Path::new("."), &file, header, no_build) {
        Ok(v) => {
            println!("{v}");
            0
        }
        Err((code, msg)) => {
            if !msg.is_empty() {
                eprintln!("{msg}");
            }
            code
        }
    }
}

/// `slean build --aot-update <generation>`: the background library update [`crate::aot::spawn_update`]
/// starts, reporting to its log.
fn run_update(plan: &Plan, jobs: usize, generation: u64) -> i32 {
    let t = Instant::now();
    match crate::aot::update(plan, jobs, generation) {
        Ok(r) => {
            eprintln!(
                "aot (generation {generation}): {} modules, {} compiled; {} {} ({:.1} s)",
                r.modules,
                r.compiled,
                r.lib.display(),
                if r.linked { "linked" } else { "up to date" },
                t.elapsed().as_secs_f64()
            );
            0
        }
        Err(e) if e == crate::aot::SUPERSEDED => {
            eprintln!("aot (generation {generation}): {e}");
            0
        }
        Err(e) => {
            eprintln!("error: aot (generation {generation}): {e}");
            1
        }
    }
}
