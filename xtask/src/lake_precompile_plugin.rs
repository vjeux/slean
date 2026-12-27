//! `cargo xtask lake-precompile-check`'s steps on the plugins of a lakefile (`plugins`) that are Lean code alone, which slean's `lake`
//! loads in memory (spec 015 FR77), each beside stock Lake.

use crate::lake_precompile_check::{build_package, messages, run_in, shared_libraries};
use std::path::Path;

/// spec 015 FR77: a plugin of the lakefile's that is Lean code alone: two modules and no root, the file named after the second, whose
/// initializer runs. It counts how often that ran, writes each module's own names into its file, and has a linter, an attribute, an option and
/// a command. `Use` loads it and doesn't import it, `Imports` does both, beside a precompiled library, and `Without` neither: nothing of the
/// plugin's is there. `Fails` loads one whose initializer fails, `NoName` one whose file is no module's.
const PLUGIN: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"pl\"\ndefaultTargets = [\"Fast\"]\n\n[[lean_lib]]\nname = \"Records\"\nlibName = \"pl_Audit_Records\"\nroots = []\nglobs = [\"Audit.Base\", \"Audit.Records\"]\nprecompileModules = true\n\n[[lean_lib]]\nname = \"Fast\"\nprecompileModules = true\nplugins = [\"Records:shared\"]\n\n[[lean_lib]]\nname = \"Loads\"\nroots = [\"Use\", \"Again\", \"Imports\"]\nplugins = [\"Records:shared\"]\n\n[[lean_lib]]\nname = \"Without\"\nroots = [\"NoCommand\", \"NoAttribute\", \"NoOption\"]\n\n[[lean_lib]]\nname = \"Bad\"\n\n[[lean_lib]]\nname = \"Fails\"\nplugins = [\"Bad:shared\"]\n\n[[lean_lib]]\nname = \"Two\"\nroots = [\"Two.A\", \"Two.B\"]\n\n[[lean_lib]]\nname = \"NoName\"\nplugins = [\"Two:shared\"]\n",
    ),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
    (
        "Audit/Base.lean",
        "import Lean\ninitialize Audit.runs : IO.Ref Nat ← IO.mkRef 0\n",
    ),
    (
        "Audit/Records.lean",
        r##"import Lean
import Audit.Base
namespace Audit
open Lean Elab Command Parser

initialize names : PersistentEnvExtension Name Name (Array (Array Name)) ←
  registerPersistentEnvExtension {
    name := `Audit.names
    mkInitial := pure #[]
    addImportedFn := fun all => pure all
    addEntryFn := fun s _ => s
    exportEntriesFnEx := fun env _ => .uniform <| (env.constants.map₂.toList.map (·.1)).toArray.qsort Name.quickLt
  }

register_option audit.level : Nat := { defValue := 3 }

initialize runs.modify (· + 1)
initialize marked : TagAttribute ← registerTagAttribute `audited "marked by the plugin"
initialize addLinter { run := fun stx => do
  if stx.isOfKind ``Lean.Parser.Command.declaration then
    let ofOthers := (names.getState (← getEnv)).filter (!·.isEmpty) |>.size
    logInfoAt stx m!"ran {← runs.get}, level {audit.level.get (← getOptions)}, {ofOthers} with names" }

@[builtin_command_parser] def said := leading_parser "#said" >> optional numLit
initialize commandElabAttribute.addBuiltin `Audit.said ``said fun stx => do
  runs.modify (· + 10); logInfo m!"{stx[1].getNumArgs} {← runs.get}"
"##,
    ),
    ("Fast.lean", "def fast (n : Nat) : Nat := n + 1\n"),
    (
        "Use.lean",
        "#said\n#said 3\nset_option audit.level 5 in\n@[audited] theorem a : True := trivial\ntheorem b : True := trivial\n",
    ),
    ("Again.lean", "import Use\n#said\ntheorem c : True := a\n"),
    (
        "Imports.lean",
        "import Use\nimport Fast\nimport Audit.Records\nopen Lean\n#said\n#eval Audit.runs.get\n@[audited] theorem d : fast 1 = 2 := by native_decide\n#eval show CoreM _ from return (Audit.marked.hasTag (← getEnv) ``a, Audit.marked.hasTag (← getEnv) ``b, Audit.marked.hasTag (← getEnv) ``d)\n",
    ),
    ("NoCommand.lean", "#said\n"),
    (
        "NoAttribute.lean",
        "@[audited] theorem a : True := trivial\n",
    ),
    (
        "NoOption.lean",
        "set_option audit.level 5\ntheorem a : True := trivial\n",
    ),
    ("Bad.lean", "initialize throw <| IO.userError \"no good\"\n"),
    ("Fails.lean", "example : True := trivial\n"),
    ("Two/A.lean", "def twoA := 1\n"),
    ("Two/B.lean", "def twoB := 2\n"),
    ("NoName.lean", "example : True := trivial\n"),
    ("Outside.lean", "import Use\ntheorem e : True := a\n"),
];

/// How each file of [`PLUGIN`] ends by `lake` in `dir`, with its messages, all in one build; and an edit of the plugin's: which modules are
/// built again.
fn a_plugin(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, PLUGIN, ".", lake, env)?;
    let cache = dir.join(".cache");
    let mut env = env.to_vec();
    env.push(("XDG_CACHE_HOME", &cache));
    let build = |targets: &[&str]| -> Result<Vec<String>, String> {
        let args: Vec<&str> = std::iter::once("build")
            .chain(targets.iter().copied())
            .collect();
        let o = run_in(dir, lake, &args, &env)?;
        let mut said = messages(&o.out, dir);
        said.push(format!("exit {}", o.code));
        Ok(said)
    };
    let all = ["Loads", "Without", "Fails", "NoName"];
    let mut seen = build(&all)?;
    let o = run_in(dir, lake, &["lean", "Outside.lean"], &env)?;
    seen.push(format!("Outside: exit {}, {}", o.code, o.out.trim()));
    // What says how many runs there were says one more; and a comment, which changes a module's file and not its code. (A module that loads
    // no plugin isn't built again.)
    for (what, was, is) in [
        ("an edit", "mkRef 0", "mkRef 1"),
        (
            "a comment",
            "import Lean\n",
            "import Lean\n-- (a line more)\n",
        ),
    ] {
        let base = dir.join("Audit/Base.lean");
        let text = std::fs::read_to_string(&base).map_err(|e| e.to_string())?;
        std::fs::write(&base, text.replace(was, is)).map_err(|e| e.to_string())?;
        // (twice: stock Lake builds such a plugin's modules in several jobs at once, one of which may find a file of another's gone)
        let runs = [(); 2].map(|()| run_in(dir, lake, &["build", "Loads", "Fast"], &env));
        let [first, again] = [runs[0].clone()?, runs[1].clone()?];
        let built = |l: &&str| l.contains("] Built ") && !l.contains(':');
        let lines = first.out.lines().chain(again.out.lines());
        let built: std::collections::BTreeSet<&str> = (lines.filter(built))
            .filter_map(|l| l.split_once("Built ")?.1.split(' ').next())
            .collect();
        let built: Vec<&str> = built.into_iter().collect();
        seen.push(format!("after {what}: built {}", built.join(" ")));
        seen.extend(messages(&again.out, dir));
        seen.push(format!("exit {}", again.code));
    }
    Ok(seen)
}

/// spec 015 FR77: a plugin that a whole package names, a library of a package that it requires. Its state is each module's own; its
/// initializer opens a file and begins a task that ends after the module's text; and the module runs on what `implemented_by` and `extern`
/// say. The three modules wait for each other, so all of them run at once.
const SIDE_BY_SIDE: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"side\"\ndefaultTargets = [\"Use\"]\nplugins = [\"dep/Pl:shared\"]\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\n[[lean_lib]]\nname = \"Use\"\nroots = [\"M1\", \"M2\", \"M3\"]\n",
    ),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
    ("dep/lean-toolchain", crate::util::TOOLCHAIN_FILE),
    (
        "dep/lakefile.toml",
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Pl\"\n\n[[lean_lib]]\nname = \"Meet\"\n",
    ),
    (
        "dep/Meet.lean",
        r#"def meet (me : String) : IO Unit := do
  IO.FS.createDirAll "at"
  IO.FS.writeFile s!"at/{me}" ""
  for _ in [0:1200] do
    if (← System.FilePath.readDir "at").size ≥ 3 then return
    IO.sleep 50
  throw <| IO.userError "alone"
"#,
    ),
    (
        "dep/Pl.lean",
        r#"import Lean
open Lean Elab Command
def one (_ : Nat) : Nat := 1
def two (_ : Nat) : Nat := 2
attribute [implemented_by two] one
@[extern "lean_nat_add"] opaque add (a b : Nat) : Nat
initialize saw : IO.Ref (Array Name) ← IO.mkRef #[]
initialize kept : IO.Ref (Option IO.FS.Handle) ← do IO.mkRef (some (← IO.FS.Handle.mk "kept" .append))
initialize late : Task (Except IO.Error Unit) ← IO.asTask do
  IO.sleep 1000
  (← IO.FS.Handle.mk "late" .append).putStr "written\n"
initialize addLinter { run := fun stx => do
  if stx.isOfKind ``Lean.Parser.Command.declaration then
    saw.modify (·.push (← getMainModule))
    if let some h := (← kept.get) then h.putStr s!"{← getMainModule}\n"
    logInfoAt stx m!"{← saw.get} {one 0} {add 2 3}" }
"#,
    ),
    (
        "M1.lean",
        "import Meet\ntheorem a1 : True := trivial\n#eval meet \"M1\"\ntheorem b1 : True := trivial\n",
    ),
    (
        "M2.lean",
        "import Meet\ntheorem a2 : True := trivial\n#eval meet \"M2\"\ntheorem b2 : True := trivial\n",
    ),
    (
        "M3.lean",
        "import Meet\ntheorem a3 : True := trivial\n#eval meet \"M3\"\ntheorem b3 : True := trivial\n",
    ),
    ("Outside.lean", "import M1\ntheorem c : True := a1\n"),
];

/// What the modules of [`SIDE_BY_SIDE`] say, built by `lake` in `dir`, and a file of no module; and what the plugin wrote: a line for each
/// linted declaration, and one of each task that it began, which no run may end before.
fn side_by_side(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, SIDE_BY_SIDE, ".", lake, env)?;
    let lines = |name: &str| -> Result<Vec<String>, String> {
        let text = std::fs::read_to_string(dir.join(name)).map_err(|e| format!("{name}: {e}"))?;
        let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
        lines.sort();
        Ok(lines)
    };
    let mut seen = vec![
        format!("kept {}", lines("kept")?.join(" ")),
        format!("late {}", lines("late")?.join(" ")),
    ];
    let again = run_in(dir, lake, &["build"], env)?;
    seen.extend(messages(&again.out, dir));
    let o = run_in(dir, lake, &["lean", "Outside.lean"], env)?;
    seen.push(format!("Outside: exit {}, {}", o.code, o.out.trim()));
    Ok(seen)
}

/// spec 015 FR77: plugins that stay shared libraries, each for a reason of its own: `unsafe` code in the text of its module (spec 044 FR50),
/// a name in C that C code may call (`@[export]`), what the lakefile links it with, and one that `dynlibs` names.
const STAY_SHARED: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"st\"\ndefaultTargets = [\"Use\"]\n\n[[lean_lib]]\nname = \"Unsafe\"\n\n[[lean_lib]]\nname = \"Exports\"\n\n[[lean_lib]]\nname = \"Links\"\nmoreLinkArgs = [\"-lm\"]\n\n[[lean_lib]]\nname = \"Loaded\"\n\n[[lean_lib]]\nname = \"Use\"\nplugins = [\"Unsafe:shared\", \"Exports:shared\", \"Links:shared\", \"InMemory:shared\"]\ndynlibs = [\"Loaded:shared\"]\n\n[[lean_lib]]\nname = \"InMemory\"\n",
    ),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
    (
        "Unsafe.lean",
        r#"import Lean
unsafe def sameImpl (a b : Nat) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
@[implemented_by sameImpl] opaque same (a b : Nat) : Bool
initialize Lean.Elab.Command.addLinter { run := fun stx => Lean.logInfoAt stx m!"unsafe {same 3 3}" }
"#,
    ),
    (
        "Exports.lean",
        r#"import Lean
@[export st_named] def named (n : Nat) : Nat := n + 1
initialize Lean.Elab.Command.addLinter { run := fun stx => Lean.logInfoAt stx m!"exports {named 1}" }
"#,
    ),
    (
        "Links.lean",
        r#"import Lean
initialize Lean.Elab.Command.addLinter { run := fun stx => Lean.logInfoAt stx "links" }
"#,
    ),
    ("Loaded.lean", "def loaded := 1\n"),
    (
        "InMemory.lean",
        r#"import Lean
initialize Lean.Elab.Command.addLinter { run := fun stx => Lean.logInfoAt stx "in memory" }
"#,
    ),
    ("Use.lean", "theorem a : True := trivial\n"),
];

/// The messages of the module that loads the plugins of [`STAY_SHARED`], built by `lake` in `dir`.
fn stay_shared(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, STAY_SHARED, ".", lake, env)?;
    let again = run_in(dir, lake, &["build"], env)?;
    Ok(messages(&again.out, dir))
}

/// The packages here: their directory's name, how `lake` builds them, and which shared libraries slean's makes: none of a plugin that is
/// Lean code alone. (Of [`PLUGIN`]'s, one has no module that its file is named after.)
const PACKAGES: &[Package] = &[
    (
        "a plugin of Lean code",
        "lean-plugin",
        a_plugin,
        &["pl_Two"],
    ),
    ("a plugin, side by side", "side-by-side", side_by_side, &[]),
    (
        "plugins that stay shared",
        "stay-shared",
        stay_shared,
        &["st_Exports", "st_Links", "st_Loaded", "st_Unsafe"],
    ),
];

type Builds = fn(&Path, &Path, &[(&str, &Path)]) -> Result<Vec<String>, String>;
type Package = (&'static str, &'static str, Builds, &'static [&'static str]);

/// How `lake`, whose environment has `env`, builds [`PACKAGES`] beside the `reference`, under `scratch`: a line for each, or what's wrong.
pub(crate) fn check(
    scratch: &Path,
    lake: &Path,
    env: &[(&str, &Path)],
    reference: &Path,
) -> Vec<(&'static str, Result<String, String>)> {
    let one = |&(what, dir, builds, shared): &Package| {
        let at = |side: &str| scratch.join(format!("{dir}-{side}"));
        let mine = builds(&at("slean"), lake, env);
        // Three tries for stock Lake, and one for slean's: stock Lake makes a plugin that several modules load in several jobs at once, one of which
        // now and then finds a file of another's gone, so its build fails by its own fault. (No pattern for other checks: here no build is meant to
        // fail, and one that does says nothing of slean.)
        let lean = || {
            let _ = std::fs::remove_dir_all(at("lean"));
            builds(&at("lean"), reference, &[])
        };
        let lean = lean().or_else(|_| lean()).or_else(|_| lean());
        let made = made_in(&at("slean"));
        let said = match lean {
            Ok(lean) if mine.as_ref() == Ok(&lean) && made == shared => Ok(lean.join("; ")),
            lean => Err(format!(
                "{mine:?}\nLean's:\n{lean:?}\nshared libraries {made:?}, not {shared:?}"
            )),
        };
        (what, said)
    };
    PACKAGES.iter().map(one).collect()
}

/// The names of the shared libraries under `dir`.
fn made_in(dir: &Path) -> Vec<String> {
    let mut libs = Vec::new();
    shared_libraries(dir, &mut libs);
    let name = |l: &std::path::PathBuf| {
        let name = l.file_stem()?.to_string_lossy().into_owned();
        Some(name.strip_prefix("lib").unwrap_or(&name).to_string())
    };
    let mut names: Vec<String> = libs.iter().filter_map(name).collect();
    names.sort();
    names
}
