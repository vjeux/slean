//! `cargo xtask lake-precompile-check`: slean's `lake` (slean-lake) builds the libraries Lake
//! precompiles with no shared library when their code is pure Lean, and their code still runs for
//! their importers as Lake's precompiled build runs it (spec 015 FR21, DEC-3).

use crate::lake_precompile_c as in_c;
use crate::lake_precompile_plugin as plugin;
use crate::util::{Args, repo_root};
use slean_oracle::toolchain::users_command;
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
      declined for what it loads), and build no shared library where Lean's build makes them;
      and once stock Lake (LAKE) built the workspace, slean's `lake build` must build the modules
      that import precompiled code once more, with the same messages, and then nothing. The same
      workspace built in turns by both, `precompileModules` turned on and off, must always hold
      what stock Lake builds from nothing (FR76). The packages of tests/precompile must build: their
      files say what the code of precompiled libraries computes, or why it is refused (FR77).
      First, packages of its own: a module-system library precompiling a `@[builtin_term_parser]`
      and a module whose quotations use its syntax, and a precompiled library importing a
      dependency whose meta section registers a linter over `withSetOptionIn` (Batteries' under
      Aesop), and one importing a dependency with C code, must build with both lakes; a precompiled library mixing `builtin_initialize` and
      `initialize` must give both the same values: in an importer, in an executable, and loaded with
      `lean --load-dynlib` and `--plugin`; and so must one that has Lean only through another, also
      with no home or one that cannot be made (spec 007 FR11). A lakefile's plugins of Lean code alone
      run in memory, with no shared library, and say what stock Lake's say. BIN is a slean toolchain's lake (default
      target/slean-toolchain/bin/lake), LAKE Lean's (default $LEAN_SYSROOT/bin/lake), DIR Lean's
      source tree (default target/lean4).
";

/// The targets built, each of which imports precompiled code: `Downstream` through a module of
/// `Foo` (`precompileModules`) whose reference a `builtin_initialize` sets, `LibDownstream` through
/// `Lib` (`precompileLibrary`), `LibImports` (`precompileImports`), and `Lib` itself, which Lake
/// does not precompile for its own modules.
const TARGETS: &[&str] = &["Downstream", "LibDownstream", "LibImports", "Lib"];

#[derive(Clone)]
pub(crate) struct Outcome {
    pub code: i32,
    pub out: String,
    pub err: String,
}

pub(crate) fn run_in(
    dir: &Path,
    exe: &Path,
    args: &[&str],
    env: &[(&str, &Path)],
) -> Result<Outcome, String> {
    outcome(&mut command_in(dir, exe, args, env))
}

pub(crate) fn command_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &Path)]) -> Command {
    let mut c = users_command(exe);
    c.args(args)
        .current_dir(dir)
        // No CDN (spec 035 FR16: on by default): these checks build everything themselves; and no
        // proof-term cache (spec 017 DEC-8), whose hits and misses would make builds compared here
        // differ (spec 040 FR54's parity defaults).
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .envs(env.iter().copied());
    c
}

fn outcome(c: &mut Command) -> Result<Outcome, String> {
    let o = c
        .output()
        .map_err(|e| format!("{}: {e}", c.get_program().to_string_lossy()))?;
    Ok(Outcome {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    })
}

/// A copy of the directory tree `from` at `to`, but its `.lake` and the test's scripts.
pub(crate) fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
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
pub(crate) fn messages(text: &str, ws: &Path) -> Vec<String> {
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
pub(crate) fn shared_libraries(dir: &Path, out: &mut Vec<PathBuf>) {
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
/// own process rather than a session of a server that never read what it loads.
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

/// spec 015 FR82: a precompiled library (`P`) whose modules mix `builtin_initialize` and
/// `initialize`, one of them (`M`) a module file that does so in both phases, its importer (`U`)
/// and a program with it (`main`). (`moreLinkArgs`: a shared library is made of it.) In `Late`, a program too, an attribute is applied after an
/// `initialize` that asks whether it was, which only the module's C says; it is a precompiled library's
/// module too (`Q`), with an importer (`V`).
const INIT_ORDER: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"o\"\ndefaultTargets = [\"U\", \"V\", \"main\", \"late\", \"P\"]\n\n[[lean_lib]]\nname = \"P\"\nroots = [\"P\", \"P2\", \"M\"]\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\ndefaultFacets = [\"shared\"]\n\n[[lean_lib]]\nname = \"Q\"\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"U\"\n\n[[lean_lib]]\nname = \"V\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n\n[[lean_exe]]\nname = \"late\"\nroot = \"Late\"\n",
    ),
    (
        "P.lean",
        "initialize r : IO.Ref Nat ← IO.mkRef 1\nbuiltin_initialize r.modify (· * 10)\ninitialize r.modify (· + 1)\nbuiltin_initialize twice : Nat ← return 2 * (← r.get)\nprivate builtin_initialize hidden : IO.Ref Nat ← IO.mkRef 1\ninitialize hidden.modify (· + 1)\nbuiltin_initialize hidden.modify (· * 10)\ndef shown : IO Nat := hidden.get\ndef data : List Nat := [1, 2]\n",
    ),
    (
        "P2.lean",
        "import P\ninitialize r.modify (· + 3)\nbuiltin_initialize r.modify (· * 2)\ninitialize last : Nat ← r.get\n",
    ),
    (
        "M.lean",
        "module\npublic initialize m : IO.Ref Nat ← IO.mkRef 1\nbuiltin_initialize m.modify (· * 10)\ninitialize m.modify (· + 1)\npublic meta initialize mm : IO.Ref Nat ← IO.mkRef 2\nmeta builtin_initialize mm.modify (· * 10)\nmeta initialize mm.modify (· + 1)\ndef one : IO Unit := m.modify (· + 1)\ndef two : IO Unit := m.modify (· * 10)\nattribute [init] two\nattribute [init] one\npublic initialize marked : Nat ← m.get\n",
    ),
    (
        "U.lean",
        "import P2\nimport M\n#eval return (← r.get, twice, ← shown, last, data)\n#eval return (← m.get, marked, ← mm.get)\n",
    ),
    (
        "Main.lean",
        "import P2\nimport M\ndef main : IO Unit := do IO.println s!\"{← r.get} {twice} {← shown} {last} {← m.get} {marked} {data}\"\n",
    ),
    (LATE.0, LATE.1),
    ("Q.lean", LATE.1),
    ("V.lean", "import Q\n#eval (before, after)\n"),
];

const LATE: (&str, &str) = (
    "Late.lean",
    "import Lean.Parser.Term\nopen Lean Parser\ndef late : Parser := leading_parser \"⊢⊢ \" >> termParser\ndef known : IO Bool := return (((← builtinTokenTable.get).find? \"⊢⊢\").isSome)\ninitialize before : Nat ← return (← known).toNat\nattribute [builtin_term_parser] late\ninitialize after : Nat ← return (← known).toNat\ndef main : IO Unit := IO.println s!\"{before} {after}\"\n",
);

/// spec 015 FR94: a precompiled library (`moreLinkArgs`: a shared library is made of it) and a program with it, each
/// with what other instructions are good for: products and quotients of floating-point numbers, shifts by a variable, long
/// multiplications.
const ANY_CPU: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"any\"\ndefaultTargets = [\"U\", \"main\"]\n\n[[lean_lib]]\nname = \"P\"\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"U\"\n\n[[lean_lib]]\nname = \"C\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
    ),
    (
        "P.lean",
        "@[noinline] def P.scale (x y : Float) (n : Nat) : Float := (x * y + n.toFloat).sqrt - x / y\n@[noinline] def P.mix (a b : UInt64) : UInt64 := (a <<< b) ^^^ (a >>> b) ^^^ (a &&& ~~~b)\n@[noinline] def P.wide (a b : Nat) : Nat := a * b + 1\ndef P.shown : String := s!\"{P.scale 3 4 5} {P.mix 0x123456789 7} {P.wide 4000000000 5000000001}\"\n",
    ),
    ("U.lean", "import P\n#eval P.shown\n"),
    // (an `extern c inline` has the module made of its C)
    (
        "C.lean",
        "@[extern c inline \"#1 + 1\"] def next (n : UInt32) : UInt32 := n + 1\n@[noinline] def C.scale (x y : Float) (n : UInt32) : Float := (x * y + (next n).toFloat).floor - x / y\n@[noinline] def C.mix (a b : UInt64) : UInt64 := (a <<< b) ^^^ (a >>> b) ^^^ (a &&& ~~~b)\n",
    ),
    (
        "Main.lean",
        "import P\nimport C\n@[noinline] def here (x : Float) (b : UInt64) : Float := x * x + (b <<< 3).toFloat\ndef main : IO Unit := IO.println s!\"{P.shown} {here 1.5 9} {C.scale 3 4 5} {C.mix 0x123456789 7}\"\n",
    ),
];

/// A C compiler as some systems have it (CentOS Stream 10): it compiles for CPUs with AVX2, FMA and BMI2 unless it's told
/// otherwise.
const NEWER_CC: &str = "#!/bin/sh\nexec cc -march=x86-64-v3 \"$@\"\n";

/// What [`ANY_CPU`]'s program and library say, and that their code, and that of Lean's own library in the toolchain
/// `sysroot`, runs on every x86-64 CPU.
fn any_cpu(dir: &Path, lake: &Path, sysroot: &Path) -> Result<String, String> {
    let mut env = vec![("LEAN_SYSROOT", sysroot)];
    let cc = dir.join("newer-cc");
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        slean_test_env::script(&cc, NEWER_CC);
        env.push(("CC", &cc));
    }
    build_package(dir, ANY_CPU, ".", lake, &env)?;
    let build = dir.join(".lake/build");
    let program = build.join("bin/main");
    let o = run_in(dir, &program, &[], &[])?;
    let mut libraries = Vec::new();
    shared_libraries(&build, &mut libraries);
    let [library] = &libraries[..] else {
        return Err(format!("not one shared library: {libraries:?}"));
    };
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        crate::any_cpu::check(&program, "lp_any_")?;
        crate::any_cpu::check(library, "lp_any_")?;
        crate::any_cpu::check_library(sysroot)?;
    }
    Ok(format!("exit {}, {}{}", o.code, o.out.trim(), o.err.trim()))
}

/// The directories of [`initializers_in_memory`]'s package.
const IN_MEMORY: &str = "initorder-memory";

/// What the importers of [`INIT_ORDER`]'s libraries see where these are of Lean code alone, so that slean's
/// `lake` makes no shared library of them (FR21); and a file of the module system, which imports one module.
fn initializers_in_memory(
    dir: &Path,
    lake: &Path,
    env: &[(&str, &Path)],
) -> Result<Vec<String>, String> {
    let mut files = INIT_ORDER.to_vec();
    let lakefile = files[0].1.replace("moreLinkArgs = [\"-lm\"]\n", "");
    let lakefile = lakefile.replace("defaultFacets = [\"shared\"]\n", "");
    let lakefile = lakefile.replace(", \"main\", \"late\", \"P\"]", ", \"W\"]");
    let lakefile = format!("{lakefile}\n[[lean_lib]]\nname = \"W\"\n");
    files[0].1 = &lakefile;
    files.push((
        "W.lean",
        "module\npublic meta import M\n#eval return (← m.get, marked)\n",
    ));
    build_package(dir, &files, ".", lake, env)?;
    // (the messages, replayed)
    let again = run_in(dir, lake, &["build", "U", "V", "W"], env)?;
    Ok(messages(&again.out, dir))
}

/// spec 015 FR77: a precompiled module (`M`) with `initialize` declarations that imports one of Lake's, of which slean's
/// program has no initializer since it initializes nothing; a module of its library's own between (`M.Between`); and what a
/// file that imports it sees, and one of the module system.
const BESIDE_LAKE: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"b\"\ndefaultTargets = [\"U\", \"W\"]\n\n[[lean_lib]]\nname = \"M\"\nprecompileModules = true\n\n[[lean_lib]]\nname = \"U\"\n\n[[lean_lib]]\nname = \"W\"\n",
    ),
    ("M/Between.lean", "module\npublic meta import Lake.Toml\n"),
    (
        "M.lean",
        "module\npublic meta import M.Between\npublic meta import Lean.Util.Trace\npublic initialize m : IO.Ref Nat ← IO.mkRef 1\ninitialize m.modify (· + 1)\nmeta initialize Lean.registerTraceClass `Elab.once\npublic meta initialize mm : IO.Ref Nat ← IO.mkRef 2\nmeta initialize mm.modify (· * 10)\n",
    ),
    (
        "U.lean",
        "import M\nset_option trace.Elab.once true\n#eval return (← m.get, ← mm.get)\n",
    ),
    (
        "W.lean",
        "module\npublic meta import M\nset_option trace.Elab.once true\n#eval return (← m.get, ← mm.get)\n",
    ),
];

/// What the importers in [`BESIDE_LAKE`]'s package see.
fn initializers_beside_lake(
    dir: &Path,
    lake: &Path,
    env: &[(&str, &Path)],
) -> Result<Vec<String>, String> {
    build_package(dir, BESIDE_LAKE, ".", lake, env)?;
    // (the messages, replayed)
    let again = run_in(dir, lake, &["build"], env)?;
    Ok(messages(&again.out, dir))
}

/// What [`INIT_ORDER`]'s package, built by `lake` in `dir`, computes: in the importer, in its two
/// programs, and in a `lean` that loads the library's shared library (`dynlib`) either way.
fn initializers(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, INIT_ORDER, ".", lake, env)?;
    let build = dir.join(".lake/build");
    let mut seen = Vec::new();
    // (the importers' messages, replayed)
    let again = run_in(dir, lake, &["build", "U", "V"], env)?;
    seen.extend(messages(&again.out, dir));
    for exe in ["main", "late"] {
        let o = run_in(dir, &build.join("bin").join(exe), &[], &[])?;
        seen.push(format!(
            "{exe}: exit {}, {}{}",
            o.code,
            o.out.trim(),
            o.err.trim()
        ));
    }
    let mut libs = Vec::new();
    shared_libraries(&build, &mut libs);
    // (the library's; stock Lake also makes one for each of its modules)
    let whole = libs.iter().find(|l| {
        l.file_name()
            .is_some_and(|n| n.to_string_lossy().contains("libo_P."))
    });
    let whole = whole.ok_or("no shared library of `P`")?.to_string_lossy();
    let path = build.join("lib/lean");
    let mut env = env.to_vec();
    env.push(("LEAN_PATH", &path));
    for flag in ["--load-dynlib", "--plugin"] {
        let lean = lake.with_file_name("lean");
        let o = run_in(dir, &lean, &[&format!("{flag}={whole}"), "U.lean"], &env)?;
        seen.push(format!(
            "{flag}: exit {}, {}{}",
            o.code,
            o.out.trim(),
            o.err.trim()
        ));
    }
    Ok(seen)
}

/// spec 015 FR18: a precompiled library (`L`) that has Lean's modules only through another (`P`), and
/// calls functions of Lean's that slean's program does not have (`moreLinkArgs`: a shared library is made
/// of each).
const THROUGH: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"t\"\ndefaultTargets = [\"U\"]\n\n[[lean_lib]]\nname = \"P\"\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"L\"\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"U\"\n",
    ),
    (
        "P.lean",
        "import Lean\nopen Lean\nregister_option p.opt : Nat := { defValue := 7 }\n",
    ),
    (
        "L.lean",
        "import P\nopen Lean\n@[noinline] def L.see (o : Options) : Nat := p.opt.get o\ninitialize IO.eprintln \"L\"\n",
    ),
    ("U.lean", "import L\n#eval L.see {}\n"),
];

/// spec 007 FR11: [`THROUGH`]'s package with a program that calls functions of Lean's which slean's library lacks,
/// built and run by `lake` in `dir` where nothing can be kept for the user: with no home, or one that cannot be
/// made (`HOME` below a file: a container's user, a build of Nix). What each build says and the program prints,
/// and what slean left among the temporary files that others could change.
#[cfg(unix)]
fn without_a_home(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    use std::os::unix::fs::PermissionsExt as _;
    let mut files = THROUGH.to_vec();
    let lakefile = files[0].1.replace("[\"U\"]", "[\"U\", \"w\"]");
    let lakefile = format!("{lakefile}\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\n");
    files[0].1 = &lakefile;
    files.push((
        "Main.lean",
        "import L\nopen Lean\ndef main : IO Unit := do\n  let m := (({} : NameMap Nat).insert `a 1).insert `b 2\n  IO.println s!\"{m.toList} {L.see {}}\"\n",
    ));
    let mut seen = Vec::new();
    for homes in [None, Some("a-file/home")] {
        let ws = dir.join(if homes.is_some() {
            "cannot-be-made"
        } else {
            "none"
        });
        let temp = dir.join(format!(
            "{}-tmp",
            ws.file_name().unwrap_or_default().to_string_lossy()
        ));
        let at = |e: std::io::Error| format!("{}: {e}", ws.display());
        for d in [&ws, &temp] {
            std::fs::create_dir_all(d).map_err(at)?;
        }
        std::fs::write(dir.join("a-file"), "").map_err(at)?;
        for (name, text) in &files {
            std::fs::write(ws.join(name), text).map_err(at)?;
        }
        std::fs::write(ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE).map_err(at)?;
        let run = |exe: &Path, args: &[&str]| -> Result<Outcome, String> {
            let mut c = command_in(&ws, exe, args, env);
            for k in ["HOME", "XDG_CACHE_HOME", "XDG_CONFIG_HOME"] {
                c.env_remove(k);
            }
            c.env("TMPDIR", &temp);
            if let Some(home) = homes {
                c.env("HOME", dir.join(home));
            }
            outcome(&mut c)
        };
        let built = run(lake, &["build"])?;
        seen.push(format!("home {homes:?}: exit {}", built.code));
        let said = messages(&built.out, &ws);
        seen.extend(said.iter().map(|m| in_lakes_words(m, dir)));
        let ran = run(&ws.join(".lake/build/bin/w"), &[])?;
        seen.push(format!(
            "exit {}, {}{}",
            ran.code,
            ran.out.trim(),
            ran.err.trim()
        ));
        for left in std::fs::read_dir(&temp).map_err(at)?.flatten() {
            let mode = left.metadata().map_err(at)?.permissions().mode() & 0o777;
            if mode != 0o700 {
                seen.push(format!(
                    "left with mode {mode:o}: {}",
                    left.path().display()
                ));
            }
        }
    }
    Ok(seen)
}

/// A message about a file below `dir`, each side's own directory, with the file's name as Lake has it: what
/// slean's Lake keeps of a build has slean's in its name too.
#[cfg(unix)]
fn in_lakes_words(message: &str, dir: &Path) -> String {
    let message = message.replace(&*dir.to_string_lossy(), "<dir>");
    let Some((name, rest)) = message.split_once(".slean-") else {
        return message;
    };
    let rest = rest.trim_start_matches(|c: char| c.is_ascii_hexdigit());
    format!("{name}{rest}")
}

/// spec 015 FR83: constants that a library exports under names that this process has for functions of its
/// own, read by the interpreter and by compiled code, and what they are.
const EXPORTED: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"e\"\ndefaultTargets = [\"U\"]\n\n[[lean_lib]]\nname = \"E\"\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"U\"\n",
    ),
    (
        "E.lean",
        "@[export lean_io_get_tid] def E.n : UInt32 := 5\n@[export lean_io_get_random_bytes] def E.l : List Nat := [1, 2, 3]\n",
    ),
    (
        "U.lean",
        "import E\ndef sum (k : Nat) : Nat := Id.run do\n  let mut s := 0\n  for _ in [0:k] do s := s + E.n.toNat + E.l.length\n  return s\n#eval (E.n, E.l, sum 100000)\n",
    ),
];
const EXPORTED_ARE: &str = "info: U.lean:6:0: (5, [1, 2, 3], 800000)";

/// spec 015 FR87: a library with two roots, whose initializers an import runs only with `meta`, and modules
/// that import it without: what they read of its constants, and what they may not use.
const WITHOUT_META: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"m\"\n\n[[lean_lib]]\nname = \"D\"\nroots = [\"D.One\", \"D.Two\"]\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"N\"\nroots = [\"Std.Mine\", \"Lean.Mine\"]\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"Use\"\nglobs = [\"Use.+\"]\n",
    ),
    // (modules of the package, named as Lean's own are)
    (
        "Std/Mine.lean",
        "module\npublic section\ninitialize ofStd : UInt64 ← return 48\n",
    ),
    (
        "Lean/Mine.lean",
        "module\npublic section\ninitialize ofLean : UInt64 ← return 49\n",
    ),
    (
        "D/One.lean",
        "module\npublic import Lean\npublic meta import Lean\npublic section\nopen Lean Parser\ninitialize registerBuiltinAttribute { name := `d_mark, descr := \"d\", add := fun _ _ _ => pure () }\ninitialize d_ext : SimplePersistentEnvExtension Nat (Array Nat) ← registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun _ => #[] }\n@[builtin_term_parser] def d_parser : Parser := leading_parser \"d⊢ \" >> termParser\ninitialize count : IO.Ref UInt64 ← IO.mkRef 47\ninitialize count.modify (· + 1)\ninitialize number : UInt64 ← count.get\ndef list : List Nat := (List.range 3).map (· + 1)\n",
    ),
    (
        "D/Two.lean",
        "module\npublic import D.One\npublic def two : Nat := list.length\n",
    ),
    (
        "Use/Constants.lean",
        "module\npublic import D.One\npublic import D.Two\ndef read (_ : Unit) := (number, list)\n#eval read ()\ntheorem read_eq : read () = (48, [1, 2, 3]) := by native_decide\n",
    ),
    (
        "Use/Both.lean",
        "module\npublic import D.One\npublic meta import D.Two\ndef read (_ : Unit) := (number, list)\n#eval read ()\n",
    ),
    (
        "Use/Named.lean",
        "module\npublic import Std.Mine\npublic import Lean.Mine\ndef read (_ : Unit) := (ofStd, ofLean)\n#eval read ()\n",
    ),
    (
        "Use/Attribute.lean",
        "module\npublic import D.One\n@[d_mark] def x := 1\n",
    ),
    (
        "Use/Parser.lean",
        "module\npublic import D.One\npublic meta import Lean\nopen Lean in\nmeta def q (s : Syntax) : Bool := match s with | `(d⊢ $_) => true | _ => false\n",
    ),
    (
        "Use/Extension.lean",
        "module\npublic import D.One\npublic meta import Lean\nopen Lean in\nmeta def e : CoreM Nat := return (d_ext.getState (← getEnv)).size\n",
    ),
];

/// What `lake` in `dir` says of [`WITHOUT_META`]'s modules `uses`: whether each is built, and its messages.
fn without_meta(
    dir: &Path,
    lake: &Path,
    env: &[(&str, &Path)],
    uses: &[&str],
) -> Result<Vec<String>, String> {
    let write = |(name, text): &(&str, &str)| {
        let p = dir.join(name);
        std::fs::create_dir_all(p.parent().unwrap_or(dir))?;
        std::fs::write(&p, text)
    };
    (WITHOUT_META.iter())
        .try_for_each(write)
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    let cache = dir.join(".cache");
    let mut env = env.to_vec();
    env.push(("XDG_CACHE_HOME", &cache));
    let mut said = Vec::new();
    for u in uses {
        let o = run_in(dir, lake, &["build", &format!("Use.{u}")], &env)?;
        said.push(format!("{u}: exit {}", o.code));
        said.extend(messages(&o.out, dir));
    }
    Ok(said)
}

/// The messages of `U` in [`THROUGH`]'s package, built by `lake` in `dir`.
fn through(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, THROUGH, ".", lake, env)?;
    let again = run_in(dir, lake, &["build"], env)?;
    Ok(messages(&again.out, dir))
}

/// spec 015 FR18: two libraries with a link argument, each with functions of `Std.Time` that slean's program
/// lacks and compiles for it, from code that both need.
const TWO_PLUGINS: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"two\"\ndefaultTargets = [\"Both\"]\n\n[[lean_lib]]\nname = \"First\"\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"Second\"\nprecompileModules = true\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"Both\"\n\n[[lean_lib]]\nname = \"One\"\n",
    ),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
    (
        "First.lean",
        "import Std.Time\nopen Std.Time\ndef first (s : String) : String :=\n  match DateTime.fromISO8601String s with\n  | .ok d => d.toHTTPDateString\n  | .error e => e\n",
    ),
    (
        "Second.lean",
        "import Std.Time\nopen Std.Time\ndef second (s : String) : String :=\n  match DateTime.fromRFC822String s with\n  | .ok d => d.toRFC850String\n  | .error e => e\n",
    ),
    (
        "Both.lean",
        "import First\nimport Second\n#eval first \"2024-01-02T03:04:05Z\"\n#eval second \"Tue, 02 Jan 2024 03:04:05 +0000\"\n",
    ),
    (
        "One.lean",
        "import Second\n#eval second \"Tue, 02 Jan 2024 03:04:05 +0000\"\n",
    ),
];

/// The messages of [`TWO_PLUGINS`]'s modules: that of a file that loads both libraries, then that of one that loads
/// the second alone, in a process of its own.
fn two_plugins(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, TWO_PLUGINS, ".", lake, env)?;
    let cache = dir.join(".cache");
    let mut env = env.to_vec();
    env.push(("XDG_CACHE_HOME", &cache));
    let said = run_in(dir, lake, &["build", "Both", "One"], &env)?;
    Ok(messages(&said.out, dir))
}

/// spec 015 FR77: files beside a precompiled library of pure Lean that have commands and attributes of Lake's, which Lake's own library
/// registers: one that imports `Lake`, one that has it through another, and one of no module; and one that imports a module of Lake's that
/// registers nothing.
const ON_LAKE: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"onlake\"\ndefaultTargets = [\"Fast\"]\n\n[[lean_lib]]\nname = \"Fast\"\nprecompileModules = true\n\n[[lean_lib]]\nname = \"Files\"\nroots = [\"Direct\", \"Between\", \"Through\", \"Reads\"]\n",
    ),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
    ("Fast.lean", "def fast (n : Nat) : Nat := n + 1\n"),
    (
        "Direct.lean",
        "import Fast\nimport Lake\nopen Lake DSL\npackage mine\nlean_lib Mine\n@[default_target] lean_exe tool\nscript greet do return 0\n#eval fast 1\n",
    ),
    ("Between.lean", "import Lake\ndef between : Nat := 40\n"),
    (
        "Through.lean",
        "import Between\nimport Fast\n@[script] def go : Lake.ScriptFn := fun _ => return 0\n#eval fast between\n",
    ),
    (
        "Reads.lean",
        "import Fast\nimport Lake.Util.Version\n#eval (fast 2, toString (({} : Lake.StdVer)))\n",
    ),
    (
        "Loose.lean",
        "import Fast\nimport Lake\nopen Lean\n#eval show CoreM Unit from do\n  IO.println s!\"{fast 3} {isAttribute (← getEnv) `package}\"\n",
    ),
];

/// How each file of [`ON_LAKE`] ends by `lake` in `dir`, with its messages; and what the editor is told to load for one of them: how many
/// libraries, and the first one's name.
fn on_lake(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, ON_LAKE, ".", lake, env)?;
    let cache = dir.join(".cache");
    let mut env = env.to_vec();
    env.push(("XDG_CACHE_HOME", &cache));
    let mut seen = Vec::new();
    for module in ["Direct", "Through", "Reads"] {
        let o = run_in(dir, lake, &["build", module], &env)?;
        let said = messages(&o.out, dir);
        seen.push(format!("{module}: exit {}, {}", o.code, said.join("; ")));
    }
    let o = run_in(dir, lake, &["lean", "Loose.lean"], &env)?;
    seen.push(format!("Loose: exit {}, {}", o.code, o.out.trim()));
    let o = run_in(dir, lake, &["setup-file", "Direct.lean"], &env)?;
    let setup = slean_base::json::Tree::of(&o.out)
        .map_err(|e| format!("setup-file: {e}: {}{}", o.out, o.err))?;
    let plugins = setup
        .get("plugins")
        .and_then(|p| p.as_array())
        .unwrap_or_default();
    let path = |p: &slean_base::json::Tree<'_>| {
        p.get("path")
            .unwrap_or(p)
            .as_str()
            .unwrap_or_default()
            .to_string()
    };
    let first = plugins.first().map(path).unwrap_or_default();
    let first = first
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or_default()
        .to_string();
    seen.push(format!("{} to load, first {first}", plugins.len()));
    Ok(seen)
}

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
pub(crate) fn build_package(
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
            std::fs::write(&toolchain, crate::util::TOOLCHAIN_FILE).map_err(|e| e.to_string())?;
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
    // slean's `lean` must build the modules: it runs their initializers.
    let sysroot = lake
        .parent()
        .and_then(Path::parent)
        .ok_or("--slean: a toolchain's bin/lake")?
        .to_path_buf();
    let reference = crate::util::stock_program(args.value("reference"), "lake")?;
    let files = crate::tcb::Files::of(&sysroot);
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
    // spec 015 FR82, FR18: the order of `builtin_initialize` and `initialize`, and a library that has
    // Lean through another, also for a user without a home (spec 007 FR11), with each lake.
    let slean_env = [("LEAN_SYSROOT", sysroot.as_path())];
    type Values = fn(&Path, &Path, &[(&str, &Path)]) -> Result<Vec<String>, String>;
    let packages: &[(&str, &str, Values)] = &[
        ("initializers' order", "initorder", initializers),
        ("the same, in memory", IN_MEMORY, initializers_in_memory),
        (
            "Lake's, imported",
            "initorder-lake",
            initializers_beside_lake,
        ),
        ("Lean through another", "through", through),
        ("one of two plugins", "plugins", two_plugins),
        ("Lake's own commands", "onlake", on_lake),
        ("Lean by its symbols", "by-symbol", in_c::by_symbol),
        #[cfg(unix)]
        ("without a home", "homeless", without_a_home),
    ];
    for &(what, dir, values) in packages {
        // (its modules call `DateTime.toHTTPDateString`, which Lean 4.36 brought: stock Lean refuses them before)
        if dir == "plugins" && slean_base::lean_release::MINOR < 36 {
            println!(
                " 0. {what:<22} not on Lean {}",
                slean_base::lean_release::VERSION
            );
            continue;
        }
        let mine = values(&scratch.join(format!("{dir}-slean")), &lake, &slean_env);
        let lean = values(&scratch.join(format!("{dir}-lean")), &reference, &[]);
        let same = mine.is_ok() && mine == lean;
        println!(
            " 0. {what:<22} {}",
            match &lean {
                Ok(seen) if same => format!("as Lean's ({})", seen.join("; ")),
                _ => "DIFFERENT".to_string(),
            }
        );
        if !same {
            failures.push(format!("{what}:\n{mine:?}\nLean's:\n{lean:?}"));
        }
        // (and from the files of stock Lake's build, which has each module's C beside them)
        if dir == IN_MEMORY {
            let built = scratch.join(format!("{dir}-lean"));
            let mine = run_in(&built, &lake, &["build", "U", "V", "W"], &slean_env)?;
            let mine = messages(&mine.out, &built);
            let same = lean.is_ok_and(|lean| lean == mine);
            let shown = if same { "as Lean's" } else { "DIFFERENT" };
            println!(" 0. after Lake's own build {shown}");
            if !same {
                failures.push(format!("{what}, after stock Lake's build:\n{mine:?}"));
            }
        }
    }
    // spec 015 FR77: the lakefile's plugins that are Lean code alone, in memory, and those that aren't.
    for (what, said) in plugin::check(&scratch, &lake, &slean_env, &reference) {
        let shown = match &said {
            Ok(said) => format!("as Lean's ({said})"),
            Err(_) => "DIFFERENT".to_string(),
        };
        println!(" 0. {what:<22} {shown}");
        if let Err(why) = said {
            failures.push(format!("{what}:\n{why}"));
        }
    }
    // spec 015 FR18: a slean whose library somebody changed, and the one that it's a copy of.
    let built = scratch.join("by-symbol-slean");
    let mine =
        in_c::beside_a_changed_library(&scratch.join("changed"), &built, &sysroot, &reference);
    let same = mine
        .as_ref()
        .is_ok_and(|m| m[..] == in_c::BESIDE_A_CHANGED_LIBRARY);
    let shown = if same { "each its own" } else { "WRONG" };
    println!(" 0. a changed library      {shown}");
    if !same {
        let are = in_c::BESIDE_A_CHANGED_LIBRARY;
        failures.push(format!("a changed library: {mine:?}, not {are:?}"));
    }
    // spec 003 FR25: functions of the user's under names of Lean's, as their definitions say. (Stock Lean runs its own.)
    if cfg!(target_os = "linux") {
        let seen = in_c::leans_names(&scratch.join("leans-names"), &lake);
        let shown = if seen.is_ok() {
            "each its own function"
        } else {
            "WRONG"
        };
        println!(" 0. names of Lean's        {shown}");
        failures.extend(seen.err().map(|e| format!("names of Lean's: {e}")));
    }
    // spec 015 FR77: the packages whose files say what they must find.
    failures.extend(crate::lake_precompile_packages::check(
        &repo_root().join("tests/precompile"),
        &lake,
        &reference,
        &sysroot,
        &scratch.join("packages"),
    ));
    // spec 015 FR83: a library's constants with the names of other functions.
    let dir = scratch.join("exported");
    let mine = build_package(&dir, EXPORTED, ".", &lake, &slean_env)
        .and_then(|()| run_in(&dir, &lake, &["build"], &slean_env))
        .map(|o| messages(&o.out, &dir));
    let same = mine.as_ref().is_ok_and(|m| m[..] == [EXPORTED_ARE]);
    let shown = if same { "their own values" } else { "WRONG" };
    println!(" 0. exported constants     {shown}");
    if !same {
        failures.push(format!("exported constants: {mine:?}, not {EXPORTED_ARE}"));
    }
    // spec 015 FR94: what `lake build` compiled, and Lean's own library, on every CPU.
    let mine = any_cpu(&scratch.join("any-cpu"), &lake, &sysroot);
    const SAYS: &str =
        "exit 0, 3.373106 620684650951 20000000004000000001 74.250000 17.250000 620684650951";
    let same = mine.as_ref().is_ok_and(|m| m == SAYS);
    println!(
        " 0. on every CPU           {}",
        if same { "runs" } else { "WRONG" }
    );
    if !same {
        failures.push(format!("on every CPU: {mine:?}, not {SAYS}"));
    }
    // spec 003 FR25: the ways in which a library's functions come to Lean code.
    #[cfg(target_os = "linux")]
    failures.extend(crate::lake_precompile_libraries::check(
        &sysroot,
        reference
            .parent()
            .and_then(Path::parent)
            .ok_or("--reference: a toolchain's bin/lake")?,
        &scratch.join("libraries"),
    ));
    // spec 015 FR87: a library's constants and what it registers, imported without `meta`.
    let refused = ["Attribute", "Parser", "Extension"];
    let dir = scratch.join("nometa-slean");
    let mine = without_meta(&dir, &lake, &slean_env, &refused);
    // (`Named` last: with a `Lean.Mine` built, `import Lean` looks for the workspace's)
    let read = without_meta(&dir, &lake, &slean_env, &["Constants", "Both", "Named"]);
    let lean = without_meta(&scratch.join("nometa-lean"), &reference, &[], &refused);
    let are = [
        "Constants: exit 0",
        "info: Use/Constants.lean:5:0: (48, [1, 2, 3])",
        "Both: exit 0",
        "info: Use/Both.lean:5:0: (48, [1, 2, 3])",
        "Named: exit 0",
        "info: Use/Named.lean:5:0: (48, 49)",
    ];
    let same = read.as_ref().is_ok_and(|r| r[..] == are) && mine.is_ok() && mine == lean;
    println!(
        " 0. imported without meta  {}",
        match same {
            true => "constants have their values, the rest is refused, as Lean's",
            false => "WRONG",
        }
    );
    if !same {
        failures.push(format!(
            "imported without `meta`: {read:?}, not {are:?}\n{mine:?}\nLean's:\n{lean:?}"
        ));
    }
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
    // sessions of their own, each with the libraries it loads (`SLEAN_LOG=lake-worker` names each run); spec
    // 007 FR11: and nothing of it is said in a file that lies where others can write
    let (mut in_process, mut declined) = (0, Vec::new());
    let temp = scratch.join("tmp");
    std::fs::create_dir_all(&temp).map_err(|e| format!("{}: {e}", temp.display()))?;
    for (k, target) in TARGETS.iter().enumerate() {
        let mine = run_in(
            &ours,
            &lake,
            &["build", target],
            &[
                ("LEAN_SYSROOT", &sysroot),
                ("SLEAN_LOG", Path::new("lake-worker")),
                ("TMPDIR", &temp),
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
                .filter(|l| l.starts_with("in-process decline ") && l.contains("its setup loads "))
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
            format!("{in_process}, none declined for what it loads")
        } else {
            format!("WRONG: {in_process} ran in-process; declined: {declined:?}")
        }
    );
    if !sessions_ok {
        failures.push(format!(
            "in-process sessions: {in_process} ran; declined for what they load:\n{}",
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
    let slean = || {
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
    let left: Vec<String> = std::fs::read_dir(&temp)
        .map_err(|e| format!("{}: {e}", temp.display()))?
        .filter_map(|e| Some(e.ok()?.file_name().to_string_lossy().into_owned()))
        .collect();
    println!(
        " {}. temporary files       {}",
        TARGETS.len() + 4,
        if left.is_empty() {
            "none left"
        } else {
            "WRONG"
        }
    );
    if !left.is_empty() {
        failures.push(format!("left among the temporary files: {left:?}"));
    }
    // spec 004 FR82: its own copies of the toolchain are changed on purpose, the one it's given never.
    failures.extend(files.are_the_same().err());
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-precompile-check:\n{}", failures.join("\n\n")))
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// spec 007 FR11, spec 004 FR71: what the two lakes say of a file below their directories is compared
    /// without what is each one's own in its path.
    #[test]
    fn a_files_name_is_lakes_own() {
        let lean = "error: /w/lean/cache/outputs/t/b8474bc9094450a1.json: read failed";
        let slean = "error: /w/slean/cache/outputs/t/b8474bc9094450a1.slean-732464028c67eabf.json: read failed";
        let same = "error: <dir>/cache/outputs/t/b8474bc9094450a1.json: read failed";
        assert_eq!(in_lakes_words(lean, Path::new("/w/lean")), same);
        assert_eq!(in_lakes_words(slean, Path::new("/w/slean")), same);
        let other = in_lakes_words(&slean.replace("read failed", "gone"), Path::new("/w/slean"));
        assert_ne!(other, same);
    }
}
