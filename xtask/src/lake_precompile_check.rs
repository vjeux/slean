//! `cargo xtask lake-precompile-check`: slean's `lake build` builds the libraries Lake precompiles
//! natively when their code is pure Lean, with no shared library, and their code still runs for
//! their importers as Lake's precompiled build runs it (spec 015 FR21, spec 031 DEC-6).

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask lake-precompile-check [--slean BIN] [--reference LAKE] [--lean-src DIR]`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference", "lean-src"])?;
    run(&args)
}

pub const USAGE: &str = "  lake-precompile-check [--slean BIN] [--reference LAKE] [--lean-src DIR]
      Checks spec 015 FR21 (spec 031 DEC-6) on Lean's tests/lake/tests/precompileLink workspace
      (`precompileModules` over a `builtin_initialize`, `precompileLibrary`,
      `precompileImports`): slean's `lake build` of each importing target must take the native
      path (SLEAN_LOG=lake-native), succeed, and report the messages Lean's precompiled build
      reports (its `#eval`s of the precompiled modules' initialized references), and build no
      shared library where Lean's build makes them; and once Lake's own build (SLEAN_OFF=lake-native)
      built the workspace, slean's default path must build nothing again. BIN is a slean toolchain's lake (default
      target/slean-toolchain/bin/lake), LAKE Lean's (default $LEAN_SYSROOT/bin/lake), DIR Lean's
      source tree (default target/lean4).
";

/// The targets built, each of which imports precompiled code: `Downstream` through a module of
/// `Foo` (`precompileModules`) whose reference a `builtin_initialize` sets, `LibDownstream` through
/// `Lib` (`precompileLibrary`), `LibImports` (`precompileImports`), and `Lib` itself, which Lake
/// does not precompile for its own modules.
const TARGETS: &[&str] = &["Downstream", "LibDownstream", "LibImports", "Lib"];

struct Outcome {
    code: i32,
    out: String,
    err: String,
}

fn run_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &Path)]) -> Result<Outcome, String> {
    let o = Command::new(exe)
        .args(args)
        .current_dir(dir)
        // No CDN (spec 037 FR4: on by default): these checks build everything themselves; and no
        // proof-term cache (spec 038 DEC-3), whose hits and misses would make builds compared here
        // differ (spec 040 FR54's parity defaults).
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_TUNE")
        .env_remove("SLEAN_DAEMON")
        .env_remove("SLEAN_OFF")
        .env_remove("SLEAN_LOG")
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    Ok(Outcome {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    })
}

/// A copy of the directory tree `from` at `to`, but its `.lake` and the test's scripts.
fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for e in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let name = e.file_name();
        if name == ".lake" || name == "test.sh" || name == "clean.sh" {
            continue;
        }
        let (src, dst) = (e.path(), to.join(&name));
        if src.is_dir() {
            copy_tree(&src, &dst)?;
        } else {
            std::fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        }
    }
    Ok(())
}

/// The messages `lean` reported in a build's output (`info:`, `warning:` and `error:` lines), the
/// workspace's directory as `<ws>`, sorted.
fn messages(text: &str, ws: &Path) -> Vec<String> {
    let ws = ws.to_string_lossy();
    let mut out: Vec<String> = text
        .replace(ws.as_ref(), "<ws>")
        .lines()
        .filter(|l| {
            ["info:", "warning:", "error:"]
                .iter()
                .any(|p| l.starts_with(p))
        })
        .map(str::to_string)
        .collect();
    out.sort();
    out
}

/// The shared libraries under `dir`.
fn shared_libraries(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            shared_libraries(&p, out);
        } else if p
            .extension()
            .is_some_and(|x| x == "so" || x == "dylib" || x == "dll")
        {
            out.push(p);
        }
    }
}

fn last_line(path: &Path) -> String {
    std::fs::read_to_string(path)
        .unwrap_or_default()
        .lines()
        .last()
        .unwrap_or("")
        .to_string()
}

pub fn run(args: &Args) -> Result<(), String> {
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    // slean's `lean` must build the modules: it runs their initializers (`SLEAN_INTERNAL_NATIVE_IMPORTS`).
    let sysroot = lake
        .parent()
        .and_then(Path::parent)
        .ok_or("--slean: a toolchain's bin/lake")?
        .to_path_buf();
    let reference = match args.value("reference") {
        Some(r) => PathBuf::from(r),
        None => PathBuf::from(
            std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT or pass --reference")?,
        )
        .join("bin/lake"),
    };
    let lean_src = args
        .value("lean-src")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/lean4"));
    let test = lean_src.join("tests/lake/tests/precompileLink");
    if !test.join("lakefile.lean").is_file() {
        return Err(format!("{}: no lakefile.lean", test.display()));
    }
    let scratch = repo_root().join("target/lake-precompile-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let ours = scratch.join("slean");
    let theirs = scratch.join("lean");
    copy_tree(&test, &ours)?;
    copy_tree(&test, &theirs)?;
    let native_log = scratch.join("native.log");
    let native_log_var = PathBuf::from(format!("lake-native={}", native_log.display()));
    let mut failures = Vec::new();
    for (k, target) in TARGETS.iter().enumerate() {
        let mine = run_in(
            &ours,
            &lake,
            &["build", target],
            &[("SLEAN_LOG", &native_log_var), ("LEAN_SYSROOT", &sysroot)],
        )?;
        let path = last_line(&native_log);
        let lean = run_in(&theirs, &reference, &["build", target], &[])?;
        let native = path.starts_with("native:");
        let same = mine.code == 0
            && lean.code == 0
            && messages(&mine.out, &ours) == messages(&lean.out, &theirs);
        let shown: Vec<String> = messages(&mine.out, &ours)
            .iter()
            .filter_map(|m| m.rsplit_once(": ").map(|(_, v)| v.to_string()))
            .collect();
        println!(
            " {}. {target:<14} exit {}  {}",
            k + 1,
            mine.code,
            match (native, same) {
                (true, true) if shown.is_empty() => "native, as Lean's".to_string(),
                (true, true) => format!("native, as Lean's ({})", shown.join(", ")),
                (false, _) => format!("NOT NATIVE ({path})"),
                (true, false) => "DIFFERENT".to_string(),
            }
        );
        if !native || !same {
            failures.push(format!(
                "lake build {target} (native log: {path}):\n{}{}\nLean's:\n{}{}",
                mine.out, mine.err, lean.out, lean.err
            ));
        }
    }
    let (mut mine, mut lean) = (Vec::new(), Vec::new());
    shared_libraries(&ours.join(".lake"), &mut mine);
    shared_libraries(&theirs.join(".lake"), &mut lean);
    let ok = mine.is_empty() && !lean.is_empty();
    println!(
        " {}. shared libraries      {}",
        TARGETS.len() + 1,
        if ok {
            format!("none built (Lean's build made {})", lean.len())
        } else {
            format!("WRONG: slean {}, Lean {}", mine.len(), lean.len())
        }
    );
    if !ok {
        failures.push(format!(
            "shared libraries: slean built {mine:?}; Lean built {}",
            lean.len()
        ));
    }
    // A workspace Lake's own build built first (its shared libraries, their traces in importers'
    // traces) stays with Lake's own build: natively, every importer of a precompiled library would
    // be built again (native precompilation mixes no shared library into traces).
    let lakeown = scratch.join("lakeown");
    copy_tree(&test, &lakeown)?;
    let mut first = Vec::new();
    for target in TARGETS {
        let o = run_in(
            &lakeown,
            &lake,
            &["build", target],
            &[
                ("SLEAN_OFF", Path::new("lake-native")),
                ("LEAN_SYSROOT", &sysroot),
            ],
        )?;
        first.push(o.code);
    }
    let again_log = scratch.join("lakeown.log");
    let again_spec = PathBuf::from(format!("lake-native={}", again_log.display()));
    let (mut codes, mut paths, mut rebuilt) = (Vec::new(), Vec::new(), Vec::new());
    for target in TARGETS {
        let o = run_in(
            &lakeown,
            &lake,
            &["build", target],
            &[("SLEAN_LOG", &again_spec), ("LEAN_SYSROOT", &sysroot)],
        )?;
        codes.push(o.code);
        paths.push(last_line(&again_log));
        rebuilt.extend(
            o.out
                .lines()
                .filter(|l| l.contains("] Built "))
                .map(String::from),
        );
    }
    let ok = first.iter().chain(codes.iter()).all(|&c| c == 0) && rebuilt.is_empty();
    println!(
        " {}. Lake's own build first  {}",
        TARGETS.len() + 2,
        if ok {
            "then replayed by slean's default path".to_string()
        } else {
            format!("WRONG: {} job(s) built again", rebuilt.len())
        }
    );
    if !ok {
        failures.push(format!(
            "after Lake's own build (exits {first:?}), slean's default path (exits {codes:?}, paths {paths:?}) built again:\n{}",
            rebuilt.join("\n")
        ));
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-precompile-check:\n{}", failures.join("\n\n")))
    }
}
