//! `cargo xtask stale-native-check` (spec 015 FR4, FR8): the ahead-of-time code a package's
//! modules had before an edit never runs after it. Each scenario edits the files of a workspace
//! slean's `lake` builds and of a copy stock Lake builds: what a build stores, and what `lean`
//! evaluates after it, must be stock's. The scenario says when slean's library is built: an edit
//! after that leaves it old, as it is for a user until an update has linked it again.
//!
//! Each runs with default settings (DEC-6): the library there loads for nothing, and `lake` starts
//! no update of it. With `SLEAN_AOT=1` it loads while it is current; the check then holds its lock
//! (`.lake/build/slean/aot.lock`), so that `lake` starts no update either (spec 015 FR37).
//!
//! One scenario holds the library's other way to run a value that is not the module's: a constant
//! made from an `initialize` value, which each module of a `lake build` process has its own of
//! (spec 015 FR48, spec 044 OQ1).

use crate::util::{Args, par_map, reference_sysroot};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  stale-native-check --toolchain DIR [--stock DIR] [--keep]
      Edits modules whose code `lake build` and `lean` run (an `elab`, what `#eval` calls) while
      the package's ahead-of-time library is from before the edit, and holds both to stock Lake
      (spec 015 FR4, FR8), with `.slean` and with `.olean` files: with default settings, which
      use no such library, and with `SLEAN_AOT=1`. DIR is a slean toolchain; --keep leaves the
      workspaces.
";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain", "stock"])?;
    args.check(&["toolchain", "stock", "keep"])?;
    let slean = PathBuf::from(args.value("toolchain").ok_or(USAGE)?);
    let stock = match args.value("stock") {
        Some(dir) => PathBuf::from(dir),
        None => reference_sysroot()?,
    };
    let scratch = std::env::temp_dir().join(format!("slean-stale-native-{}", std::process::id()));
    let failures = check(&slean, &stock, &scratch);
    if args.has("keep") {
        println!("workspaces: {}", scratch.display());
    } else {
        let _ = std::fs::remove_dir_all(&scratch);
    }
    if failures.is_empty() {
        println!("stale-native-check: ok");
        return Ok(());
    }
    Err(format!("stale-native-check:\n{}", failures.join("\n\n")))
}

/// A step of a scenario.
enum Step {
    /// Writes a file of the workspace.
    Write(&'static str, String),
    /// `lake build` of the package's library: stock's exit code.
    Build,
    /// `lake ARGS`: stock's exit code.
    Lake(&'static [&'static str]),
    /// `lake build main` and the program it links from the modules' objects: stock's exit codes and
    /// output.
    Program,
    /// slean's library brought up to date with the modules as they are built (`lean build
    /// --aot-update`); `overlay`: into an overlay on the library there was (spec 015 FR7).
    Update { overlay: bool },
    /// `lake env lean ARGS`, in a process of its own and through the session server: stock's exit
    /// code and output. When slean's build stored `.olean` files, stock's `lean` reads what they
    /// hold too. `loads`: the library is current, and loaded with `SLEAN_AOT=1`.
    Lean {
        args: &'static [&'static str],
        loads: bool,
    },
}
use Step::{Build, Lake, Lean, Program, Update, Write};

const PROBE: Step = Lean {
    args: &["Probe.lean"],
    loads: false,
};

/// The workspace's lakefile, which requires `dep`, and `used` from the directory given.
fn lakefile(used: Option<&str>) -> String {
    let require =
        |name: &str, path: &str| format!("[[require]]\nname = \"{name}\"\npath = \"{path}\"\n\n");
    format!(
        "name = \"co\"\ndefaultTargets = [\"Co\"]\n\n{}{}[[lean_lib]]\nname = \"Co\"\nglobs = [\"Co.+\"]\n\n\
         [[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
        require("dep", "dep"),
        used.map_or(String::new(), |path| require("used", path)),
    )
}

/// `Co.M2`: an elaborator that runs `f2`, which reads `v2`.
fn m2(v2: u32) -> Step {
    let text = format!(
        "import Lean\nopen Lean Elab Term\ndef v2 : Nat := {v2}\ndef f2 (n : Nat) : Nat := n * 2 + v2\n\
         elab \"theval\" : term => return mkNatLit (f2 2)\n"
    );
    Write("Co/M2.lean", text)
}

fn m6(v6: u32) -> Step {
    let text = format!("import Co.M2\ndef v6 : Nat := {v6}\ndef f6 (n : Nat) : Nat := f2 n + v6\n");
    Write("Co/M6.lean", text)
}

/// `Co.M7` stores what `Co.M2`'s elaborator gives, and imports a dependency, whose files are
/// `.olean`s. The library is built.
fn elaborator(edits: Vec<Step>) -> Vec<Step> {
    let m7 = "import Dep\nimport Co.M6\ndef w : Nat := theval\n";
    let probe = "import Co.M7\n#print w\n#eval [v2, f2 2, v6, f6 2, theval]\n";
    let mut steps = vec![
        m2(10),
        m6(1),
        Write("Co/M7.lean", m7.into()),
        Write("Probe.lean", probe.into()),
        Build,
        Update { overlay: false },
        Lean {
            args: &["Probe.lean"],
            loads: true,
        },
    ];
    steps.extend(edits);
    steps
}

/// `Co.D` is imported privately under a `meta import`: for its IR alone.
fn ir_alone() -> Vec<Step> {
    let d = |k: u32| {
        let text = format!("module\npublic def d (n : Nat) : Nat := n + {k}\n");
        Write("Co/D.lean", text)
    };
    let b = "module\nimport Co.D\npublic def b (n : Nat) : Nat := d n + 0\n";
    let a = "module\npublic meta import Co.B\npublic meta def a (n : Nat) : Nat := b n\n";
    let probe = "module\npublic meta import Co.A\n#eval a 41\n";
    vec![
        d(1),
        Write("Co/B.lean", b.into()),
        Write("Co/A.lean", a.into()),
        Write("Probe.lean", probe.into()),
        Build,
        Update { overlay: false },
        Lean {
            args: &["Probe.lean"],
            loads: true,
        },
        d(2),
        Build,
        PROBE,
    ]
}

/// One process imports `Co.R`, changes `Co.F` and builds it, imports it again under `Co.S`, and
/// evaluates in both environments, the first still with its own `f`, and `late`, which it had not
/// run before. A module's `[init]` declarations run once in a process (`interpretedModInits`):
/// both read the one `r` and `b`, set by the library's initializer, and `s`, first imported after
/// the edit, is set by the new `f`.
fn imports_twice() -> Vec<Step> {
    let f = "def f (n : Nat) : Nat := n + 10\ndef late (n : Nat) : Nat := n + 20\n";
    let r = "import Co.F\ninitialize r : IO.Ref Nat ← IO.mkRef 7\ninitialize b : Bool ← pure true\n\
             def g (n : Nat) : Nat := f n * 2\n\
             def readR : IO Nat := do r.modify (· + 1); if b then r.get else pure 0\n";
    let s =
        "import Co.R\ninitialize s : IO.Ref Nat ← IO.mkRef (f 0)\ndef readS : IO Nat := s.get\n";
    let twice = r#"import Lean
open Lean
unsafe def look (env : Environment) (withS : Bool) : IO Unit := do
  let f ← IO.ofExcept (env.evalConst (Nat → Nat) {} `f)
  let g ← IO.ofExcept (env.evalConst (Nat → Nat) {} `g)
  let r ← IO.ofExcept (env.evalConst (IO Nat) {} `readR)
  let s ← if withS then IO.ofExcept (env.evalConst (IO Nat) {} `readS) else pure (pure 0)
  IO.println s!"{f 1} {g 1} {← r} {← s}"
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let load (m : Name) : IO Environment := do
    enableInitializersExecution
    importModules #[{ module := m }] {} (loadExts := true)
  let first ← load `Co.R
  look first false
  IO.FS.writeFile "Co/F.lean" "def f (n : Nat) : Nat := n + 110\ndef late (n : Nat) : Nat := n + 120\n"
  discard <| IO.Process.run { cmd := "lake", args := #["build"] }
  look (← load `Co.S) true
  look first false
  let late ← IO.ofExcept (first.evalConst (Nat → Nat) {} `late)
  IO.println (late 1)
"#;
    vec![
        Write("Co/F.lean", f.into()),
        Write("Co/R.lean", r.into()),
        Write("Co/S.lean", s.into()),
        Write("Twice.lean", twice.into()),
        Build,
        Update { overlay: false },
        Lean {
            args: &["--run", "Twice.lean"],
            loads: true,
        },
    ]
}

/// Two modules of one `lake build`, in one process, with the library loaded for their dependency:
/// `Co.B` imports `Co.X` first, whose extension takes the index `mine` has in `Co.A`. Code of the
/// library reads `mine` through the constant `data`: with `Co.A`'s in `Co.B` too, it counted in
/// `Co.X`'s extension, a state of the same type (10040 stored for `b`, stock's 70), and
/// `native_decide` proved of `indexIs` what it disproves of the index it compares by definition.
/// `data` is written each way the library must still know for a package's own: named as one of
/// Lean's declarations, exported under a C name, or made by a function exported so.
fn extensions_numbered_apart(data: &str) -> Vec<Step> {
    let x = "import Lean\nopen Lean\n\
             initialize other : SimplePersistentEnvExtension Nat Nat ←\n  \
             registerSimplePersistentEnvExtension {\n    \
             addEntryFn := (· + ·), addImportedFn := fun _ => 1000 }\n";
    let e = format!(
        "import Lean\nopen Lean Elab Command Term\n\
         structure Data where\n  ext : SimplePersistentEnvExtension Nat Nat\n  scale : Nat\n\
         initialize mine : SimplePersistentEnvExtension Nat Nat ←\n  \
         registerSimplePersistentEnvExtension {{\n    addEntryFn := (· + ·)\n    \
         addImportedFn := fun es => es.foldl (fun n a => a.foldl (· + ·) n) 0 }}\n{data}\n\
         def indexIs (n : Nat) : Bool := Lean.data.ext.toEnvExtension.idx == n\n\
         elab \"add \" n:num : command => modifyEnv (Lean.data.ext.addEntry · n.getNat)\n\
         elab \"total\" : term => \
         return mkNatLit (Lean.data.ext.getState (← getEnv) * Lean.data.scale)\n"
    );
    let a = |edit: u32| {
        let text = format!(
            "import Dep\nimport Co.E\nadd 3\ndef a : Nat := total\n\
             theorem a_index : indexIs mine.toEnvExtension.idx := by native_decide\n-- {edit}\n"
        );
        Write("Co/A.lean", text)
    };
    let b = |edit: u32| {
        let text = format!(
            "import Co.X\nimport Co.A\nadd 4\ndef b : Nat := total\n\
             theorem b_index : indexIs mine.toEnvExtension.idx := by native_decide\n-- {edit}\n"
        );
        Write("Co/B.lean", text)
    };
    let probe = "import Co.B\n#print a\n#print b\n#eval indexIs mine.toEnvExtension.idx\n";
    vec![
        Write("Co/X.lean", x.into()),
        Write("Co/E.lean", e),
        a(1),
        b(1),
        Write("Probe.lean", probe.into()),
        Build,
        Update { overlay: false },
        Lean {
            args: &["Probe.lean"],
            loads: true,
        },
        a(2),
        b(2),
        Build,
        PROBE,
    ]
}

/// `Co.E`'s elaborator runs `step`, of the dependency `used`, which slean builds too. The library
/// holds both, but its index names `used`'s modules in that package's own build directory, which
/// `left` stops the workspace from reading: `step` changed since, but not `Co.E`, for which the
/// library loaded (Dec 21: `a` stored as 21, stock's 35, and `native_decide` proved the 21).
fn dependency_left(left: Vec<Step>) -> Vec<Step> {
    let e = "import Lean\nimport Used\nopen Lean Elab Term\n\
             elab \"total\" : term => return mkNatLit (step 7)\n";
    let f = "import Dep\nimport Co.E\ntheorem wrong : step 7 = 21 := by native_decide\n";
    let mut steps = vec![
        Write("lakefile.toml", lakefile(Some("used"))),
        Write("used/lakefile.toml", USED.into()),
        used("used/Used.lean", 3),
        Write("Co/E.lean", e.into()),
        Write(
            "Co/A.lean",
            "import Dep\nimport Co.E\ndef a : Nat := total\n".into(),
        ),
        Write("Probe.lean", "import Co.A\n#print a\n#eval step 7\n".into()),
        Build,
        Update { overlay: false },
        Lean {
            args: &["Probe.lean"],
            loads: true,
        },
    ];
    steps.extend(left);
    steps.extend([Build, PROBE, Write("Co/F.lean", f.into()), Build]);
    steps
}

const USED: &str =
    "name = \"used\"\ndefaultTargets = [\"Used\"]\n\n[[lean_lib]]\nname = \"Used\"\n";

fn used(path: &'static str, by: u32) -> Step {
    Write(path, format!("def step (n : Nat) : Nat := n * {by}\n"))
}

/// A module edited alone: its file and name, how `Co.G` imports it, and its text before and after.
/// It defines `f`.
struct Edit {
    file: &'static str,
    module: &'static str,
    import: &'static str,
    before: &'static str,
    after: &'static str,
    /// Whether `lean` cannot run it (an `@[extern]`, which the interpreter wants native code of).
    compiled_only: bool,
}

/// `Co.F`'s edits.
const F: Edit = Edit {
    file: "Co/F.lean",
    module: "Co.F",
    import: "public import",
    before: "def f (n : Nat) : Nat := n + 10\n",
    after: "def f (n : Nat) : Nat := n + 20\n",
    compiled_only: false,
};

/// The edits whose old code can stay in what was compiled from other modules, each a scenario: the
/// function's body, as each kind of import sees it, and an attribute alone, which changes what the
/// modules that use `f` run, or what their code calls. Of a `module` file, `@[export]` names and
/// `meta` marks are in its `.olean` and not in its `.ir`.
const EDITS: &[(&str, Edit)] = &[
    ("a body, imported publicly", F),
    (
        "a body, imported privately",
        Edit {
            import: "import",
            ..F
        },
    ),
    (
        "a private body, `import all`",
        Edit {
            import: "import all",
            before: "private def k : Nat := 10\ndef f (n : Nat) : Nat := n + k\n",
            after: "private def k : Nat := 20\ndef f (n : Nat) : Nat := n + k\n",
            ..F
        },
    ),
    (
        "a body in a dependency",
        Edit {
            file: "dep/Dep.lean",
            module: "Dep",
            ..F
        },
    ),
    (
        "a constant's value",
        Edit {
            before: "def k : Nat := 10\n@[inline] def f (n : Nat) : Nat := n + k\n",
            after: "def k : Nat := 20\n@[inline] def f (n : Nat) : Nat := n + k\n",
            ..F
        },
    ),
    (
        "`@[export]` names swapped",
        Edit {
            before: "@[export co_f, noinline] def f (n : Nat) : Nat := n + 10\n\
                     @[export co_f2, noinline] def f2 (n : Nat) : Nat := n + 20\n",
            after: "@[export co_f2, noinline] def f (n : Nat) : Nat := n + 10\n\
                    @[export co_f, noinline] def f2 (n : Nat) : Nat := n + 20\n",
            ..F
        },
    ),
    (
        "`@[extern]` added",
        Edit {
            before: "def f0 (a b : @& Nat) : Nat := a * b\ndef f (n : Nat) : Nat := f0 n 10\n",
            after: "@[extern \"lean_nat_add\"] def f0 (a b : @& Nat) : Nat := a * b\n\
                    def f (n : Nat) : Nat := f0 n 10\n",
            compiled_only: true,
            ..F
        },
    ),
    (
        "`@[implemented_by]` added",
        Edit {
            before: "def f0 (n : Nat) : Nat := n + 20\ndef f (n : Nat) : Nat := n + 10\n",
            after: "def f0 (n : Nat) : Nat := n + 20\n\
                    @[implemented_by f0] def f (n : Nat) : Nat := n + 10\n",
            ..F
        },
    ),
    (
        "`@[csimp]` added",
        Edit {
            before: "def run (n : Nat) : Nat := n + 20\n\
                     @[implemented_by run] def f0 (n : Nat) : Nat := n + 10\n\
                     @[noinline] def f (n : Nat) : Nat := n + 10\n\
                     theorem f_eq : @f = @f0 := by funext n; rfl\n",
            after: "def run (n : Nat) : Nat := n + 20\n\
                    @[implemented_by run] def f0 (n : Nat) : Nat := n + 10\n\
                    @[noinline] def f (n : Nat) : Nat := n + 10\n\
                    @[csimp] theorem f_eq : @f = @f0 := by funext n; rfl\n",
            ..F
        },
    ),
    (
        "`@[init]` taken away",
        Edit {
            before: "def mk : IO Nat := pure 10\n@[init mk] opaque k : Nat\n\
                     def f (n : Nat) : Nat := n + k\n",
            after: "def mk : IO Nat := pure 10\nopaque k : Nat\ndef f (n : Nat) : Nat := n + k\n",
            ..F
        },
    ),
    (
        "`@[inline]` for `@[noinline]`",
        Edit {
            before: "@[noinline] def f (n : Nat) : Nat := n + 10\n",
            after: "@[inline] def f (n : Nat) : Nat := n + 10\n",
            ..F
        },
    ),
    (
        "`@[specialize]` added",
        Edit {
            before: "def twice (h : Nat → Nat) : Nat → Nat\n  | 0 => 10\n  | n + 1 => h (twice h n)\n\
                     def f (n : Nat) : Nat := twice (· + 1) n\n",
            after: "@[specialize] def twice (h : Nat → Nat) : Nat → Nat\n  | 0 => 10\n\
                    \x20 | n + 1 => h (twice h n)\ndef f (n : Nat) : Nat := twice (· + 1) n\n",
            ..F
        },
    ),
];

/// The scenario of an [`Edit`]: `Co.G` uses `f`, `Co.H` what `Co.G` made of it, `Co.E` in an
/// elaborator, whose value `Co.W` stores. After the edit, and after the text is put back: what the
/// build stored, `lean` and the package's program, with the library as it was and brought up to date.
fn edited(e: &Edit) -> Vec<Step> {
    let f = |text: &str| Write(e.file, format!("module\n\npublic section\n{text}"));
    let g = format!(
        "module\n\n{} {}\n\npublic section\ndef g (n : Nat) : Nat := f n + 1\n",
        e.import, e.module
    );
    // (`List.length`: a function of Lean's that the library calls and slean lacks natively, spec 015
    // FR18)
    let h = "module\n\npublic import Co.G\n\npublic section\n\
             def h (n : Nat) : Nat := g n + (List.replicate 1 n).length\n";
    let main = format!(
        "import {}\nimport Co.H\ndef main : IO Unit := IO.println s!\"{{f 2}} {{g 2}} {{h 2}}\"\n",
        e.module
    );
    let mut steps = vec![
        f(e.before),
        Write("Co/G.lean", g),
        Write("Co/H.lean", h.into()),
        Write("Main.lean", main),
    ];
    if e.compiled_only {
        steps.extend([Program, f(e.after), Program, f(e.before), Program]);
        return steps;
    }
    let elab = format!(
        "import Lean\nimport {}\nimport Co.H\nopen Lean Elab Term\n\
         elab \"theval\" : term => return mkNatLit (f 2 * 10000 + g 2 * 100 + h 2)\n",
        e.module
    );
    let probe = "import Co.W\n#print w\n#eval (f 2, g 2, h 2, theval)\n";
    let current = || Lean {
        args: &["Probe.lean"],
        loads: true,
    };
    steps.extend([
        Write("Co/E.lean", elab),
        Write("Co/W.lean", "import Co.E\ndef w : Nat := theval\n".into()),
        Write("Probe.lean", probe.into()),
        Build,
        Program,
        Update { overlay: false },
        current(),
        f(e.after),
        Build,
        PROBE,
        Program,
        Update { overlay: true },
        current(),
        f(e.before),
        Build,
        PROBE,
        Program,
    ]);
    steps
}

/// Each scenario, and whether it is held to stock with `SLEAN_AOT=1` too.
fn scenarios() -> Vec<(&'static str, Vec<Step>, bool)> {
    let up = |overlay| Update { overlay };
    let mut all = vec![
        (
            "an elaborator edited twice",
            elaborator(vec![m2(11), Build, PROBE, m2(12), Build, PROBE]),
            true,
        ),
        (
            "edited after an overlay took its last version, then put back to the base's",
            elaborator(vec![
                m2(11),
                m6(2),
                Build,
                up(true),
                m2(12),
                Build,
                PROBE,
                m2(10),
                Build,
                PROBE,
            ]),
            true,
        ),
        (
            "edited while an overlay holds another module",
            elaborator(vec![m6(2), Build, up(true), m2(12), Build, PROBE]),
            true,
        ),
        ("a module imported for its IR alone", ir_alone(), true),
        ("a process that imports twice", imports_twice(), true),
        (
            "a constant made from an `initialize` value, in two modules of one build",
            extensions_numbered_apart("def Lean.data : Data := { ext := mine, scale := 10 }"),
            true,
        ),
        (
            "such a constant, exported",
            extensions_numbered_apart(
                "@[export co_data] def Lean.data : Data := { ext := mine, scale := 10 }",
            ),
            true,
        ),
        (
            "such a constant, made by an exported function",
            extensions_numbered_apart(
                "@[export co_make] def make (scale : Nat) : Data := { ext := mine, scale }\n\
                 def Lean.data : Data := make 10",
            ),
            true,
        ),
        // (with the library these two are wrong still, which is why it is off: DEC-6)
        (
            "a dependency cleaned, then edited",
            dependency_left(vec![Lake(&["clean", "used"]), used("used/Used.lean", 5)]),
            false,
        ),
        (
            "a dependency required from another directory",
            dependency_left(vec![
                Write("used2/lakefile.toml", USED.into()),
                used("used2/Used.lean", 5),
                Write("lakefile.toml", lakefile(Some("used2"))),
                Lake(&["update"]),
            ]),
            false,
        ),
    ];
    // (with the library some of these are wrong still, two exported names swapped for one)
    all.extend(EDITS.iter().map(|(name, e)| (*name, edited(e), false)));
    all
}

/// Every scenario, with the workspace's modules in `.slean` files and in `.olean` files, with
/// default settings and with `SLEAN_AOT=1`: what was not stock's.
pub fn check(slean: &Path, stock: &Path, scratch: &Path) -> Vec<String> {
    let all = scenarios();
    let cases: Vec<(usize, bool, bool)> = (0..all.len())
        .flat_map(|i| [(i, true), (i, false)])
        .flat_map(|(i, packs)| [(i, packs, false), (i, packs, true)])
        .filter(|&(i, _, library)| !library || all[i].2)
        .collect();
    let run = |&(i, packs, library): &(usize, bool, bool)| {
        let (name, steps, _) = &all[i];
        let files = if packs { ".slean" } else { ".olean" };
        let with = if library { ", SLEAN_AOT=1" } else { "" };
        let what = format!("{name} ({files}{with})");
        let id = format!("{i}{}{}", &files[1..2], u8::from(library));
        let w = Workspace {
            slean,
            stock,
            dir: scratch.join(&id),
            // (short: a socket's path has a limit)
            runtime: std::env::temp_dir().join(format!("ssn-{}-{id}", std::process::id())),
            packs,
            library,
        };
        let r = w.run(steps);
        // Its socket gone, the session server ends when idle.
        let _ = std::fs::remove_dir_all(&w.runtime);
        println!("  {} {what}", if r.is_ok() { "ok  " } else { "FAIL" });
        r.err().map(|e| format!("{what}: {e}"))
    };
    par_map(&cases, 8, run).into_iter().flatten().collect()
}

struct Workspace<'a> {
    slean: &'a Path,
    stock: &'a Path,
    dir: PathBuf,
    /// The session server's directory.
    runtime: PathBuf,
    /// slean's build writes `.slean` files, its default; else `.olean` files (`SLEAN_PACK=0`).
    packs: bool,
    /// `SLEAN_AOT=1`; else the default, no library built or loaded.
    library: bool,
}

/// An exit code, and the output with the workspace's directory left out.
type Ran = (i32, String);

impl Workspace<'_> {
    fn ws(&self, slean: bool) -> PathBuf {
        self.dir.join(if slean { "slean" } else { "stock" })
    }

    fn exec(
        &self,
        slean: bool,
        dir: &Path,
        args: &[&str],
        env: &[(&str, &Path)],
    ) -> Result<Ran, String> {
        let bin = (if slean { self.slean } else { self.stock }).join("bin");
        let path = std::env::var_os("PATH").unwrap_or_default();
        let path =
            std::env::join_paths(std::iter::once(bin.clone()).chain(std::env::split_paths(&path)))
                .map_err(|e| e.to_string())?;
        let mut c = Command::new(bin.join(args[0]));
        c.args(&args[1..]).current_dir(dir).env("PATH", path);
        for v in [
            "LEAN_SYSROOT",
            "SLEAN_OFF",
            "SLEAN_PACK",
            "SLEAN_LOG",
            "SLEAN_AOT",
        ] {
            c.env_remove(v);
        }
        if self.library {
            c.env("SLEAN_AOT", "1");
        }
        if !self.packs {
            c.env("SLEAN_PACK", "0");
        }
        // (Lake's artifact cache as it is by default, on for slean: with `.olean` files a build
        // reads the workspace's modules there, spec 031 FR105)
        c.env_remove("LAKE_ARTIFACT_CACHE").env("SLEAN_CDN", "0");
        c.env(
            "XDG_CACHE_HOME",
            self.dir.join(if slean { "cache" } else { "stock-cache" }),
        )
        .env("XDG_RUNTIME_DIR", &self.runtime);
        for (k, v) in env {
            c.env(k, v);
        }
        let o = c.output().map_err(|e| format!("{}: {e}", args.join(" ")))?;
        let text = [o.stdout, o.stderr]
            .map(|b| String::from_utf8_lossy(&b).into_owned())
            .concat();
        Ok((
            o.status.code().unwrap_or(-1),
            text.replace(&*dir.to_string_lossy(), "<ws>"),
        ))
    }

    fn run(&self, steps: &[Step]) -> Result<(), String> {
        let io = |e: std::io::Error| e.to_string();
        let lakefile = lakefile(None);
        let dep = "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n";
        let _ = std::fs::remove_dir_all(&self.dir);
        std::fs::create_dir_all(&self.runtime).map_err(io)?;
        for slean in [true, false] {
            let ws = self.ws(slean);
            for (path, text) in [
                ("lakefile.toml", &*lakefile),
                ("dep/lakefile.toml", dep),
                ("dep/Dep.lean", "def dep : Nat := 1\n"),
            ] {
                write(&ws, path, text)?;
            }
            // The dependency's `.olean` files are stock Lean's, as `lake exe cache get` brings them.
            let (code, out) = self.exec(false, &ws.join("dep"), &["lake", "build"], &[])?;
            if code != 0 {
                return Err(format!("the dependency's build failed:\n{out}"));
            }
        }
        let library = self.ws(true).join(".lake/build/slean");
        std::fs::create_dir_all(&library).map_err(io)?;
        let lock = std::fs::File::create(library.join("aot.lock")).map_err(io)?;
        if self.library {
            lock.lock().map_err(io)?;
        }
        let log = self.dir.join("aot.log");
        let aot = PathBuf::from(format!("aot={}", log.display()));
        // What the last run says of the library: with default settings, that none loaded.
        let logged = || match std::fs::read_to_string(&log).unwrap_or_default() {
            text if text.contains("slean: loaded ") && !self.library => {
                Err(format!("a library loaded without SLEAN_AOT=1:\n{text}"))
            }
            text => Ok(text),
        };
        let mut last = String::from("at first");
        for step in steps {
            let differ = |what: &str, s: &Ran, t: &Ran| {
                let log = std::fs::read_to_string(&log).unwrap_or_default();
                Err(format!(
                    "{what}, {last}: exit {}, stock's {}\nslean:\n{}\nstock:\n{}\n{log}",
                    s.0, t.0, s.1, t.1
                ))
            };
            match step {
                Write(path, text) => {
                    write(&self.ws(true), path, text)?;
                    write(&self.ws(false), path, text)?;
                    last = format!("after {path} was written:\n{text}");
                }
                Build | Lake(_) => {
                    let args = if let Lake(args) = step {
                        args
                    } else {
                        &["build"][..]
                    };
                    let args = [&["lake"], args].concat();
                    let _ = std::fs::remove_file(&log);
                    let [s, t] = [true, false]
                        .map(|b| self.exec(b, &self.ws(b), &args, &[("SLEAN_LOG", &aot)]));
                    let (s, t) = (s?, t?);
                    if s.0 != t.0 {
                        return differ(&args.join(" "), &s, &t);
                    }
                    logged()?;
                }
                Program => {
                    let [s, t] = [true, false].map(|b| {
                        let ws = self.ws(b);
                        let main = ws.join(".lake").join("build").join("bin").join("main");
                        let built = self.exec(b, &ws, &["lake", "build", "main"], &[])?;
                        if built.0 != 0 {
                            return Ok(built);
                        }
                        self.exec(b, &ws, &[&*main.to_string_lossy()], &[])
                    });
                    let (s, t): (Ran, Ran) = (s?, t?);
                    if s != t {
                        return differ("the program", &s, &t);
                    }
                }
                Update { overlay } => {
                    lock.unlock().map_err(io)?;
                    let args = ["lean", "build", "--aot-update", "0", "-d", "."];
                    let (code, out) = self.exec(true, &self.ws(true), &args, &[])?;
                    if self.library {
                        lock.lock().map_err(io)?;
                    }
                    let over = library.join(format!(
                        "libco.overlay.slean{}",
                        std::env::consts::DLL_SUFFIX
                    ));
                    if code != 0 || over.exists() != *overlay {
                        return Err(format!(
                            "the library's update: exit {code}, overlay {}\n{out}",
                            over.exists()
                        ));
                    }
                }
                Lean { args, loads } => {
                    let args = [&["lake", "env", "lean"], *args].concat();
                    let t = self.exec(false, &self.ws(false), &args, &[])?;
                    let _ = std::fs::remove_file(&log);
                    let alone: &[(&str, &Path)] = &[
                        ("SLEAN_LOG", &aot),
                        ("SLEAN_INTERNAL_NO_SESSION_SERVER", Path::new("1")),
                    ];
                    let s = self.exec(true, &self.ws(true), &args, alone)?;
                    if s != t {
                        return differ(&args.join(" "), &s, &t);
                    }
                    let logged = logged()?;
                    if self.library && *loads && !logged.contains("slean: loaded ") {
                        return Err(format!(
                            "{}: the library was not used\n{logged}",
                            args.join(" ")
                        ));
                    }
                    if args.contains(&"--run") {
                        continue;
                    }
                    // (the environment's first run starts its server, and runs by itself)
                    let s = self.exec(true, &self.ws(true), &args, &[])?;
                    if s != t {
                        return differ(&format!("{}, served", args.join(" ")), &s, &t);
                    }
                    if !self.packs {
                        let ws = self.ws(true);
                        let lib = |p: &str| ws.join(p).join(".lake/build/lib/lean");
                        let path = std::env::join_paths(["dep", "used2", "used", ""].map(lib))
                            .map_err(|e| e.to_string())?;
                        let stored: &[(&str, &Path)] = &[("LEAN_PATH", Path::new(&path))];
                        let s = self.exec(false, &ws, &args[2..], stored)?;
                        if s != t {
                            return differ("what the build stored, read by stock Lean", &s, &t);
                        }
                    }
                }
            }
        }
        // (an update's log is made as it is started)
        if !self.library && library.join("aot.log").exists() {
            return Err("`lake` started an update of the library without SLEAN_AOT=1".into());
        }
        Ok(())
    }
}

fn write(ws: &Path, path: &str, text: &str) -> Result<(), String> {
    let p = ws.join(path);
    std::fs::create_dir_all(p.parent().unwrap_or(ws)).map_err(|e| e.to_string())?;
    std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))
}
