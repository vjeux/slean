//! `cargo xtask lake-precompile-check`: the code of the libraries Lake precompiles runs for their
//! importers as Lake's precompiled build runs it, where slean's `lake` (slean-lake) builds their shared
//! libraries and where it runs their modules' IR (spec 015 FR21, FR85).

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask lake-precompile-check [--slean BIN] [--reference LAKE] [--lean-src DIR]`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference", "lean-src"])?;
    run(&args)
}

pub const USAGE: &str = "  lake-precompile-check [--slean BIN] [--reference LAKE] [--lean-src DIR]
      Checks spec 015 FR21, FR85 (spec 031) on Lean's tests/lake/tests/precompileLink workspace
      (`precompileModules` over a `builtin_initialize`, `precompileLibrary`,
      `precompileImports`): slean's `lake build` of each importing target must succeed and report
      the messages Lean's precompiled build reports (its `#eval`s of the precompiled modules'
      initialized references), and make the shared libraries Lean's makes. With
      `SLEAN_TUNE=precompile=memory` the same, its modules run in its process as sessions (spec 044
      FR8: none declined for its native imports), and no shared library. Once stock Lake (LAKE) built
      the workspace, slean's `lake build` must report the same, and then build nothing. A workspace
      built in turns by both, `precompileModules` turned on and off, must always hold what stock Lake
      builds from nothing (FR76). On a path without a C compiler, the build of a precompiled library
      must fail and say what to install (FR85).
      First, packages of its own: a module-system library precompiling a `@[builtin_term_parser]`
      and a module whose quotations use its syntax, and a precompiled library importing a
      dependency whose meta section registers a linter over `withSetOptionIn` (Batteries' under
      Aesop), must build with both lakes; a precompiled library mixing `builtin_initialize` and
      `initialize` must give both the same values: in an importer, in an executable, and loaded with
      `lean --load-dynlib` and `--plugin`; and so must one that has Lean only through another. BIN is a slean toolchain's lake (default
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

/// `exe ARGS` in `dir`, with `env` (an empty value: the variable unset).
fn run_in(dir: &Path, exe: &Path, args: &[&str], env: &[(&str, &Path)]) -> Result<Outcome, String> {
    let mut cmd = Command::new(exe);
    cmd.args(args)
        .current_dir(dir)
        // No CDN (spec 035 FR16: on by default): these checks build everything themselves; and no
        // proof-term cache (spec 017 DEC-8), whose hits and misses would make builds compared here
        // differ (spec 040 FR54's parity defaults).
        .env("SLEAN_CDN", "0")
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("SLEAN_TUNE")
        .env_remove("SLEAN_OFF")
        .env_remove("SLEAN_LOG");
    for (name, value) in env {
        match value.as_os_str().is_empty() {
            true => cmd.env_remove(name),
            false => cmd.env(name, value),
        };
    }
    let o = cmd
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

/// spec 015 FR84: a library with two roots, whose initializers an import runs only with `meta`, and modules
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

/// spec 015 FR85: a library with `precompileModules` and a module that imports it.
const PRECOMPILED: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"p\"\ndefaultTargets = [\"U\"]\n\n[[lean_lib]]\nname = \"P\"\nprecompileModules = true\n\n[[lean_lib]]\nname = \"U\"\n",
    ),
    ("P.lean", "def P.n : Nat := 5\n"),
    ("U.lean", "import P\n#eval P.n\n"),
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

/// How slean's Lake runs a library of Lean code alone that Lake precompiles (spec 015 FR85): from its
/// shared libraries, or from its modules' IR.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Route {
    Files,
    Memory,
}

/// [`TARGETS`] of Lean's test `test` built by both lakes, in directories under `scratch`, and once more
/// after stock Lake's build: what differs.
fn link_tests(
    route: Route,
    test: &Path,
    scratch: &Path,
    lake: &Path,
    sysroot: &Path,
    reference: &Path,
) -> Result<Vec<String>, String> {
    let mut failures = Vec::new();
    let (name, tune) = match route {
        Route::Files => ("files", ""),
        Route::Memory => ("memory", "precompile=memory"),
    };
    println!("from {name}:");
    let ours = scratch.join(format!("slean-{name}"));
    let theirs = scratch.join(format!("lean-{name}"));
    copy_tree(test, &ours)?;
    copy_tree(test, &theirs)?;
    // spec 015 FR21, spec 044 FR8: without shared libraries, the modules importing precompiled code run
    // in lake's process as sessions of their own, each with its native imports (`SLEAN_LOG=lake-worker`
    // names each run)
    let (mut in_process, mut declined) = (0, Vec::new());
    for (k, target) in TARGETS.iter().enumerate() {
        let mine = run_in(
            &ours,
            lake,
            &["build", target],
            &[
                ("LEAN_SYSROOT", sysroot),
                ("SLEAN_LOG", Path::new("lake-worker")),
                ("SLEAN_TUNE", Path::new(tune)),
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
        let lean = run_in(&theirs, reference, &["build", target], &[])?;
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
    let sessions_ok = route == Route::Files || in_process > 0 && declined.is_empty();
    println!(
        " {}. in-process sessions  {}",
        TARGETS.len() + 1,
        if sessions_ok {
            format!(
                "{in_process}, {} declined for its native imports",
                declined.len()
            )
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
    let of = |libs: &[PathBuf], ws: &Path| {
        let own = |p: &PathBuf| p.strip_prefix(ws).unwrap_or(p).to_path_buf();
        libs.iter()
            .map(own)
            .collect::<std::collections::BTreeSet<_>>()
    };
    let ok = !lean.is_empty()
        && match route {
            Route::Files => of(&mine, &ours) == of(&lean, &theirs),
            Route::Memory => mine.is_empty(),
        };
    println!(
        " {}. shared libraries      {}",
        TARGETS.len() + 2,
        if ok {
            format!("{} built (Lean's build made {})", mine.len(), lean.len())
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
    // more where their traces name Lake's shared libraries, which it does not keep up to date without
    // files (spec 015 FR76), with Lake's messages, and nothing the second time.
    let lakeown = scratch.join(format!("lakeown-{name}"));
    copy_tree(test, &lakeown)?;
    let mut first = Vec::new();
    for target in TARGETS {
        let o = run_in(&lakeown, reference, &["build", target], &[])?;
        first.push((o.code, messages(&o.out, &lakeown)));
    }
    let mut slean = || {
        let (mut ran, mut rebuilt) = (Vec::new(), Vec::new());
        for target in TARGETS {
            let o = run_in(
                &lakeown,
                lake,
                &["build", target],
                &[("LEAN_SYSROOT", sysroot), ("SLEAN_TUNE", Path::new(tune))],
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
            format!("then {} jobs once more, and none", importers.len())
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
    Ok(failures)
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
    // spec 015 FR47: the module-system builtin parser package, with each lake.
    let scratch = repo_root().join("target/lake-precompile-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let mut failures = Vec::new();
    let mine = build_package(
        &scratch.join("modparser-slean"),
        MODULE_PARSER,
        ".",
        &lake,
        &[("LEAN_SYSROOT", &sysroot)],
    );
    let lean = build_package(
        &scratch.join("modparser-lean"),
        MODULE_PARSER,
        ".",
        &reference,
        &[],
    );
    println!(
        " 0. module builtin parser  {}",
        match (&mine, &lean) {
            (Ok(()), Ok(())) => "built, as Lean's".to_string(),
            (Err(_), Ok(())) => "FAILED (Lean's built)".to_string(),
            (_, Err(_)) => "Lean's build FAILED".to_string(),
        }
    );
    if let Err(e) = mine {
        failures.push(format!("module builtin parser package, slean's lake: {e}"));
    }
    if let Err(e) = lean {
        failures.push(format!("module builtin parser package, Lean's lake: {e}"));
    }
    // spec 015 FR52: the precompiled importer of a dependency's meta-section linter, with each lake.
    let mine = build_package(
        &scratch.join("metalinter-slean"),
        META_LINTER,
        "root",
        &lake,
        &[("LEAN_SYSROOT", &sysroot)],
    );
    let lean = build_package(
        &scratch.join("metalinter-lean"),
        META_LINTER,
        "root",
        &reference,
        &[],
    );
    println!(
        " 0. dependency meta linter {}",
        match (&mine, &lean) {
            (Ok(()), Ok(())) => "built, as Lean's".to_string(),
            (Err(_), Ok(())) => "FAILED (Lean's built)".to_string(),
            (_, Err(_)) => "Lean's build FAILED".to_string(),
        }
    );
    if let Err(e) = mine {
        failures.push(format!(
            "dependency meta linter packages, slean's lake: {e}"
        ));
    }
    if let Err(e) = lean {
        failures.push(format!("dependency meta linter packages, Lean's lake: {e}"));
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
    // Lean through another, with each lake.
    let slean_env = [("LEAN_SYSROOT", sysroot.as_path())];
    type Values = fn(&Path, &Path, &[(&str, &Path)]) -> Result<Vec<String>, String>;
    let packages: [(&str, &str, Values); 2] = [
        ("initializers' order", "initorder", initializers),
        ("Lean through another", "through", through),
    ];
    for (what, dir, values) in packages {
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
    }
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
    // spec 015 FR84: a library's constants and what it registers, imported without `meta`.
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
    // spec 015 FR85: the names that a library hides, declared by the file that imports it.
    let dir = scratch.join("hidden_names");
    copy_tree(&repo_root().join("tests/precompile/hidden_names"), &dir)?;
    let mine = run_in(&dir, &lake, &["build"], &slean_env)?;
    let proofs = mine.out.matches(".native_decide.ax").count();
    let same = mine.code == 0 && proofs == 5;
    let shown = if same {
        "each side runs its own"
    } else {
        "WRONG"
    };
    println!(" 0. names a library hides  {shown}");
    if !same {
        failures.push(format!(
            "names a library hides: exit {}, {proofs} of 5 theorems\n{}{}",
            mine.code, mine.out, mine.err
        ));
    }
    // spec 015 FR85: no C compiler on the path (Windows' toolchain bundles one).
    let dir = scratch.join("nocc");
    let bare = dir.join("bin");
    std::fs::create_dir_all(&bare).map_err(|e| format!("{}: {e}", bare.display()))?;
    let none = Path::new("");
    let alone = [
        ("LEAN_SYSROOT", sysroot.as_path()),
        ("PATH", &bare),
        ("CC", none),
        ("LEAN_CC", none),
    ];
    let said = build_package(&dir, PRECOMPILED, ".", &lake, &alone).err();
    let said = said.unwrap_or_default();
    let told = said.contains("error: no C compiler `cc` on the path")
        && said.contains("install one (clang or gcc")
        && !said.contains("U.lean:2:0");
    let same = told || cfg!(windows);
    let shown = if same {
        "refused, with what to install"
    } else {
        "WRONG"
    };
    println!(" 0. no C compiler          {shown}");
    if !same {
        failures.push(format!("no C compiler: {said}"));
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
    for route in [Route::Files, Route::Memory] {
        failures.extend(link_tests(
            route, &test, &scratch, &lake, &sysroot, &reference,
        )?);
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-precompile-check:\n{}", failures.join("\n\n")))
    }
}
