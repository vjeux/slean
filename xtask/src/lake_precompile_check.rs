//! `cargo xtask lake-precompile-check`: slean's `lake` (slean-lake) builds the libraries Lake
//! precompiles with no shared library when their code is pure Lean, and their code still runs for
//! their importers as Lake's precompiled build runs it (spec 015 FR21, DEC-3).

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask lake-precompile-check [--slean BIN] [--reference LAKE] [--lean-src DIR]`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference", "lean-src"])?;
    run(&args)
}

pub const USAGE: &str = "  lake-precompile-check [--slean BIN] [--reference LAKE] [--lean-src DIR]
      Checks spec 015 FR21 (spec 031) on Lean's tests/lake/tests/precompileLink workspace
      (`precompileModules` over a `builtin_initialize`, `precompileLibrary`,
      `precompileImports`): slean's `lake build` of each importing target must succeed and report
      the messages Lean's precompiled build reports (its `#eval`s of the precompiled modules'
      initialized references), running its modules in its process as sessions (spec 044 FR8: none
      declined for its native imports), and build no shared library where Lean's build makes them;
      and once stock Lake (LAKE) built the workspace, slean's `lake build` must build the modules
      that import precompiled code once more, with the same messages, and then nothing. The same
      workspace built in turns by both, `precompileModules` turned on and off, must always hold
      what stock Lake builds from nothing (FR76).
      First, packages of its own: a module-system library precompiling a `@[builtin_term_parser]`
      and a module whose quotations use its syntax, and a precompiled library importing a
      dependency whose meta section registers a linter over `withSetOptionIn` (Batteries' under
      Aesop), and one importing a dependency with C code, must build with both lakes. BIN is a slean toolchain's lake (default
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
        // No CDN (spec 035 FR16: on by default): these checks build everything themselves; and no
        // proof-term cache (spec 017 DEC-8), whose hits and misses would make builds compared here
        // differ (spec 040 FR54's parity defaults).
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_TUNE")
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

/// spec 015 FR47: a package whose precompiled module, under the module system, registers a builtin
/// term parser (`⊢ t`), and whose other module's quotation uses that syntax (loogle's
/// `Loogle.Parsers` and `Loogle.Find`). Lean's build loads the precompiled module as a plugin,
/// whose initializer registers the parser before the importer is parsed; slean's must run that
/// initializer too: from the module's private IR (no `unknown declaration` of its
/// `_regBuiltin` declarations), whatever phases the importer imports it for, and in the importer's
/// own process rather than a session of a server that never read its native imports.
const MODULE_PARSER: &[(&str, &str)] = &[
    (
        "lakefile.lean",
        "import Lake\nopen Lake DSL\n\npackage modparser\n\nlean_lib P where\n  precompileModules := true\n\n@[default_target]\nlean_lib Q\n",
    ),
    (
        "P.lean",
        "module\n\npublic import Lean.Parser.Term\n\n@[expose] public section\n\nnamespace P\nopen Lean.Parser\n\n@[builtin_term_parser]\ndef turnstile : Parser :=\n  leading_parser \"⊢ \" >> termParser\n\nend P\n",
    ),
    (
        "Q.lean",
        "module\n\npublic import Lean\npublic import P\n\nopen Lean\n\npublic def isTurnstile (stx : Syntax) : Bool :=\n  match stx with\n  | `(⊢ $_) => true\n  | _ => false\n",
    ),
];

/// spec 015 FR52: a precompiled library (`root`) whose module imports a dependency's (`dep`, not
/// precompiled) module-system module whose meta section registers a linter over
/// `withSetOptionIn` (Batteries' `unnecessarySeqFocusLinter` under Aesop). Lean's build runs that
/// initializer natively in every importer of the precompiled module; slean runs it in the
/// interpreter, which needs the IR of `Lean.Linter.Basic`, the dependency's meta import, which no
/// importer imports itself (`(interpreter) unknown declaration 'Lean.withSetOptionIn._boxed'`).
const META_LINTER: &[(&str, &str)] = &[
    (
        "dep/lakefile.lean",
        "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n",
    ),
    ("dep/Dep.lean", "import Dep.L\n"),
    (
        "dep/Dep/L.lean",
        "module\n\npublic meta import Lean.Linter.Basic\npublic meta import Lean.Elab.Command\n\npublic meta section\n\nopen Lean Elab Command\n\ndef myLinter : Linter where run := withSetOptionIn fun _ => pure ()\n\ninitialize addLinter myLinter\n\nend\n",
    ),
    (
        "root/lakefile.lean",
        "import Lake\nopen Lake DSL\n\npackage root\n\nrequire dep from \"..\" / \"dep\"\n\n@[default_target]\nlean_lib Root where\n  precompileModules := true\n",
    ),
    ("root/Root.lean", "module\n\npublic import Root.B\n"),
    (
        "root/Root/A.lean",
        "module\n\nimport Dep.L\n\npublic def a : Nat := 1\n",
    ),
    (
        "root/Root/B.lean",
        "module\n\npublic import Root.A\n\npublic def b : Nat := a + 1\n",
    ),
];

/// spec 015 FR21: a precompiled library of pure Lean that imports a dependency's library with C code, which
/// is not precompiled itself. Lean's build links the dependency's shared library into the precompiled
/// one, so that its C functions run for whoever imports that.
const C_BELOW: &[(&str, &str)] = &[
    (
        "dep/lakefile.lean",
        "import Lake\nopen Lake DSL System\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n\ntarget dep.o pkg : FilePath := do\n  let src ← inputTextFile <| pkg.dir / \"dep.c\"\n  buildO (pkg.buildDir / \"dep.o\") src #[] #[\"-fPIC\"] \"cc\"\n\nextern_lib libdepc pkg := do\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"depc\") #[← dep.o.fetch]\n",
    ),
    (
        "dep/dep.c",
        "#include <stdint.h>\nuint32_t dep_add(uint32_t a, uint32_t b) { return a + b + 1000; }\n",
    ),
    (
        "dep/Dep.lean",
        "@[extern \"dep_add\"] opaque Dep.add (a b : UInt32) : UInt32\n",
    ),
    (
        "root/lakefile.lean",
        "import Lake\nopen Lake DSL\n\npackage root\n\nrequire dep from \"..\" / \"dep\"\n\nlean_lib Root where\n  precompileModules := true\n\n@[default_target]\nlean_lib Use\n",
    ),
    (
        "root/Root.lean",
        "import Dep\n\ndef Root.next (n : UInt32) : UInt32 := Dep.add n 1\n",
    ),
    (
        "root/Use.lean",
        "import Root\n\nexample : Root.next 2 = 1003 := by native_decide\n",
    ),
];

/// The packages both lakes build: what each is, its files and the directory built.
const PACKAGES: &[(&str, &[(&str, &str)], &str)] = &[
    ("module builtin parser", MODULE_PARSER, "."),
    ("dependency meta linter", META_LINTER, "root"),
    ("C code in an import", C_BELOW, "root"),
];

/// `files` written under `dir` and the package at `dir/build` built by `lake` (`env` its
/// environment), with caches of its own: its output when the build fails.
fn build_package(
    dir: &Path,
    files: &[(&str, &str)],
    build: &str,
    lake: &Path,
    env: &[(&str, &Path)],
) -> Result<(), String> {
    for (name, text) in files {
        let p = dir.join(name);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::write(&p, text).map_err(|e| format!("{name}: {e}"))?;
        if name.ends_with("lakefile.lean") {
            let toolchain = p.with_file_name("lean-toolchain");
            std::fs::write(&toolchain, "leanprover/lean4:v4.36.0\n").map_err(|e| e.to_string())?;
        }
    }
    let cache = dir.join(".cache");
    let mut env = env.to_vec();
    env.push(("XDG_CACHE_HOME", &cache));
    let o = run_in(&dir.join(build), lake, &["build"], &env)?;
    if o.code == 0 {
        Ok(())
    } else {
        Err(format!("exit {}:\n{}{}", o.code, o.out, o.err))
    }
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
    // spec 015 FR47, FR52, FR21: packages of its own, with each lake.
    let scratch = repo_root().join("target/lake-precompile-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let mut failures = Vec::new();
    for (name, files, build) in PACKAGES {
        let dir = |side: &str| scratch.join(format!("{}-{side}", name.replace(' ', "-")));
        let env = [("LEAN_SYSROOT", sysroot.as_path())];
        let mine = build_package(&dir("slean"), files, build, &lake, &env);
        let lean = build_package(&dir("lean"), files, build, &reference, &[]);
        println!(
            " 0. {name:<22} {}",
            match (&mine, &lean) {
                (Ok(()), Ok(())) => "built, as Lean's",
                (Err(_), Ok(())) => "FAILED (Lean's built)",
                (_, Err(_)) => "Lean's build FAILED",
            }
        );
        for (whose, result) in [("slean", mine), ("Lean", lean)] {
            if let Err(e) = result {
                failures.push(format!("{name}, {whose}'s lake: {e}"));
            }
        }
    }
    // spec 015 FR76: `precompileModules` turned on and off, and edits, by turns with stock's lake.
    let turns = crate::lake_precompile_turns::check(&lake, &reference, &scratch.join("turns"));
    let wrong = if turns.is_empty() {
        "built again, as Lean's"
    } else {
        "WRONG"
    };
    println!(" 0. precompiling on, off   {wrong}");
    failures.extend(turns);
    let lean_src = args
        .value("lean-src")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/lean4"));
    let test = lean_src.join("tests/lake/tests/precompileLink");
    if !test.join("lakefile.lean").is_file() {
        failures.push(format!("{}: no lakefile.lean", test.display()));
        return Err(format!("lake-precompile-check:\n{}", failures.join("\n\n")));
    }
    let ours = scratch.join("slean");
    let theirs = scratch.join("lean");
    copy_tree(&test, &ours)?;
    copy_tree(&test, &theirs)?;
    // spec 015 FR21, spec 044 FR8: the modules importing precompiled code run in lake's process as
    // sessions of their own, each with its native imports (`SLEAN_LOG=lake-worker` names each run)
    let (mut in_process, mut declined) = (0, Vec::new());
    for (k, target) in TARGETS.iter().enumerate() {
        let mine = run_in(
            &ours,
            &lake,
            &["build", target],
            &[
                ("LEAN_SYSROOT", &sysroot),
                ("SLEAN_LOG", Path::new("lake-worker")),
            ],
        )?;
        in_process += mine
            .err
            .lines()
            .filter(|l| l.starts_with("in-process session "))
            .count();
        declined.extend(
            mine.err
                .lines()
                .filter(|l| l.starts_with("in-process decline ") && l.contains("NATIVE_IMPORTS"))
                .map(String::from),
        );
        let lean = run_in(&theirs, &reference, &["build", target], &[])?;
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
            match same {
                true if shown.is_empty() => "as Lean's".to_string(),
                true => format!("as Lean's ({})", shown.join(", ")),
                false => "DIFFERENT".to_string(),
            }
        );
        if !same {
            failures.push(format!(
                "lake build {target}:\n{}{}\nLean's:\n{}{}",
                mine.out, mine.err, lean.out, lean.err
            ));
        }
    }
    let sessions_ok = in_process > 0 && declined.is_empty();
    println!(
        " {}. in-process sessions  {}",
        TARGETS.len() + 1,
        if sessions_ok {
            format!("{in_process}, none declined for its native imports")
        } else {
            format!("WRONG: {in_process} ran in-process; declined: {declined:?}")
        }
    );
    if !sessions_ok {
        failures.push(format!(
            "in-process sessions: {in_process} ran; declined for native imports:\n{}",
            declined.join("\n")
        ));
    }
    let (mut mine, mut lean) = (Vec::new(), Vec::new());
    shared_libraries(&ours.join(".lake"), &mut mine);
    shared_libraries(&theirs.join(".lake"), &mut lean);
    let ok = mine.is_empty() && !lean.is_empty();
    println!(
        " {}. shared libraries      {}",
        TARGETS.len() + 2,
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
    // A workspace stock Lake built first: slean builds the modules that import precompiled code once
    // more (their traces name Lake's shared libraries, which slean does not keep up to date: spec
    // 015 FR76), with Lake's messages, and nothing the second time.
    let lakeown = scratch.join("lakeown");
    copy_tree(&test, &lakeown)?;
    let mut first = Vec::new();
    for target in TARGETS {
        let o = run_in(&lakeown, &reference, &["build", target], &[])?;
        first.push((o.code, messages(&o.out, &lakeown)));
    }
    let mut slean = || {
        let (mut ran, mut rebuilt) = (Vec::new(), Vec::new());
        for target in TARGETS {
            let o = run_in(
                &lakeown,
                &lake,
                &["build", target],
                &[("LEAN_SYSROOT", &sysroot)],
            )?;
            ran.push((o.code, messages(&o.out, &lakeown)));
            let built = o.out.lines().filter(|l| l.contains("] Built "));
            rebuilt.extend(built.map(String::from));
        }
        Ok::<_, String>((ran, rebuilt))
    };
    let (once, importers) = slean()?;
    let (twice, rebuilt) = slean()?;
    let ok = first.iter().all(|(code, _)| *code == 0)
        && once == first
        && twice == first
        && !importers.iter().any(|l| l.contains(" Foo.Bar "))
        && rebuilt.is_empty();
    println!(
        " {}. Lake's own build first  {}",
        TARGETS.len() + 3,
        if ok {
            format!(
                "then {} importers of its libraries built once more",
                importers.len()
            )
        } else {
            format!(
                "WRONG: {} job(s), then {} built again",
                importers.len(),
                rebuilt.len()
            )
        }
    );
    if !ok {
        failures.push(format!(
            "after Lake's own build ({first:?}), slean's lake ({once:?}) built:\n{}\nand then ({twice:?}):\n{}",
            importers.join("\n"),
            rebuilt.join("\n")
        ));
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-precompile-check:\n{}", failures.join("\n\n")))
    }
}
