//! Step 126 (spec 044 FR19): a module whose import extends one that Lake's process keeps gives an extension what `lean`
//! gives it: `addImportedFn` runs before the environment can keep values with its import (`finalizeImport` makes the
//! realization context last), so that asking for one there fails, and works in the module. And an import that is kept is
//! looked through for what no two modules may share without reading everything in it.
//!
//! Step 159 (spec 044 FR26): an import whose first statements are those of a kept one goes on from where that one's walk ended,
//! and may have a module below them in another way than it: each way of the one with each of the other.

use super::{REFERENCE, run_in, write};
use std::collections::BTreeMap;
use std::path::Path;

/// The extension: its state is made again for each module, since a cell of its own is in it, and says whether the
/// environment that `addImportedFn` got keeps values.
const EXTENSION: &str = "import Lean
open Lean

structure Asked where
  n : Nat
  deriving BEq, Hashable, TypeName

structure Seen where
  cell : IO.Ref Nat
  keeps : Bool

def keeps (env : Environment) (n : Nat) : BaseIO Bool := do
  let r ← (env.realizeValue ``Nat.add_comm (Asked.mk n) fun _ _ => return .mk (Asked.mk n)).toBaseIO
  return r matches .ok _

def seen (_ : Array (Array Name)) : ImportM (Option Seen) := do
  return some { cell := ← IO.mkRef 0, keeps := ← keeps (← read).env 1 }

initialize seenExt : PersistentEnvExtension Name Name (Option Seen) ←
  registerPersistentEnvExtension {
    mkInitial := return none
    addImportedFn := seen
    addEntryFn := fun s _ => s
    exportEntriesFn := fun _ => #[]
  }

elab \"#seen\" : command => do
  let some s := seenExt.getState (← getEnv) | throwError \"no state\"
  s.cell.modify (· + 1)
  logInfo m!\"kept at the import: {s.keeps}, now: {← keeps (← getEnv) 2}, asked: {← s.cell.get}\"
";

/// The modules and what they import. Two with the same imports make one that is kept, which the next extend.
const MODULES: [(&str, &[&str]); 7] = [
    ("A1", &["Ext"]),
    ("A2", &["Ext"]),
    ("B1", &["Ext", "A1", "A2"]),
    ("B2", &["Ext", "A1", "A2"]),
    ("C1", &["Ext", "A1", "A2", "B1", "B2"]),
    ("C2", &["Ext", "A1", "A2", "B1", "B2"]),
    ("D", &["C1", "C2"]),
];

/// How many objects may be read of a kept import of `Lean`: it's 0.9 million (Lean v4.36), was 3.7 million when what a pack's
/// reader made was read too (spec 044 FR54), and several times that with the constants, through a map that had them (v4.37: over
/// Mathlib, `lake build` stood).
const READ: u64 = 2_000_000;

/// What the modules say under slean's `lake build` and not under stock Lake's, or the other way round.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let said = |side: &str, env: &[(&str, &str)]| -> Result<Vec<String>, String> {
        let ws = scratch.join(side);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"M\"\nglobs = [\"M.+\"]\n",
        )?;
        write(&ws.join("M/Ext.lean"), EXTENSION)?;
        for (name, imports) in MODULES {
            let imports: Vec<String> = imports.iter().map(|i| format!("import M.{i}\n")).collect();
            let text = format!("{}#seen\n#seen\n", imports.concat());
            write(&ws.join(format!("M/{name}.lean")), &text)?;
        }
        let built = run_in(&ws, lake, &["build"], env)?;
        let mut lines: Vec<String> = built
            .out
            .lines()
            .filter(|l| l.contains(".lean:"))
            .map(str::to_string)
            .collect();
        lines.sort();
        if built.code != 0 || lines.len() != 2 * MODULES.len() {
            return Err(format!("{side}: {built:?}"));
        }
        Ok(lines)
    };
    let stock = said("stock", &[REFERENCE, sysroot])?;
    let kept = scratch.join("imports.log");
    let log = format!("env-loader={}", kept.display());
    let slean = said("slean", &[sysroot, ("SLEAN_LOG", &log)])?;
    let mut wrong: Vec<String> = Vec::new();
    for (side, lines, other) in [("slean", &slean, &stock), ("stock Lean", &stock, &slean)] {
        let only = lines.iter().filter(|l| !other.contains(l));
        wrong.extend(only.map(|l| format!("{side} only: {l}")));
    }
    // (else this says nothing)
    let imports = std::fs::read_to_string(&kept).map_err(|e| format!("{}: {e}", kept.display()))?;
    if !imports.lines().any(|l| l.starts_with("extend ")) {
        wrong.push(format!("no import extended another:\n{imports}"));
    }
    let read = imports.lines().filter_map(|l| {
        let n = l.strip_suffix(" objects read)")?.rsplit(' ').next()?;
        n.parse::<u64>().ok()
    });
    let read: Vec<u64> = read.collect();
    if read.is_empty() || read.iter().any(|n| *n > READ) {
        wrong.push(format!(
            "objects read of the kept imports: {read:?}, and {READ} may be"
        ));
    }
    Ok(wrong)
}

/// The ways of a module of the module system to import one, each with a letter for the names here.
const WAYS: [(&str, &str); 5] = [
    ("I", "import"),
    ("P", "public import"),
    ("A", "import all"),
    ("M", "meta import"),
    ("Q", "public meta import"),
];

/// What a module says of `Dep.X`: which of its declarations it has, and what it has of them.
const ASKS: &str = "#print shown
#print hidden
example : hidden = 2 := by decide
#eval shown
#eval hidden
#eval at_elab
#check own
";

/// What the modules of a build say, each by its file and its place there.
fn told(out: &str) -> BTreeMap<String, String> {
    let mut all = BTreeMap::new();
    let mut at: Option<String> = None;
    for line in out.lines() {
        let message = ["info: ", "warning: ", "error: "]
            .iter()
            .find_map(|kind| line.strip_prefix(kind))
            .filter(|l| l.starts_with("M/"));
        if let Some((place, said)) = message.and_then(|m| m.split_once(": ")) {
            at = Some(place.to_owned());
            all.insert(place.to_owned(), said.to_owned());
        } else if line.starts_with(['✔', '✖', 'ℹ', '⚠'])
            || ["trace: ", "Some required targets"]
                .iter()
                .any(|l| line.starts_with(l))
        {
            at = None;
        } else if let Some(said) = at.as_ref().and_then(|at| all.get_mut(at)) {
            said.push('\n');
            said.push_str(line);
        }
    }
    all
}

/// What the modules say otherwise under slean's `lake build` than under stock Lake's, where one process imports `Dep.All` in
/// each of the [`WAYS`] and then, behind the same statement, `Dep.X` below it in each of them. Of `Dep`, which stock Lake built, Lake
/// names each module the files that it may read: all three parts of one that it has as `import all`, else the first alone. (`import
/// all` was read from the files that the kept import had: "missing data file for module", in whichever builds had one.)
pub(super) fn wrong_ways(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let package = |name: &str, more: &str| {
        format!(
            "name = \"{name}\"\n{more}\n[[lean_lib]]\nname = \"{name}\"\nglobs = [\"{name}.+\"]\n"
        )
    };
    let dep = scratch.join("dep");
    write(&dep.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(
        &dep.join("lakefile.toml"),
        &package("Dep", "defaultTargets = [\"Dep\"]\n"),
    )?;
    write(
        &dep.join("Dep/X.lean"),
        "module\npublic section\n@[expose] def shown : Nat := 1\ndef hidden : Nat := 2\nprivate def own : Nat := 3\n\
         meta def at_elab : Nat := 4\n",
    )?;
    write(&dep.join("Dep/All.lean"), "module\npublic import Dep.X\n")?;
    let built = run_in(&dep, lake, &["build"], &[REFERENCE, sysroot])?;
    if built.code != 0 {
        return Err(format!("Dep: {built:?}"));
    }
    let mut wrong = Vec::new();
    for (kept, first) in WAYS {
        let said = |side: &str, env: &[(&str, &str)]| -> Result<BTreeMap<String, String>, String> {
            let ws = scratch.join(format!("{side}-{kept}"));
            write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            let require =
                "defaultTargets = [\"M\"]\n[[require]]\nname = \"Dep\"\npath = \"../dep\"\n";
            write(&ws.join("lakefile.toml"), &package("M", require))?;
            // (two with the same imports make one that's kept, and those that import both come after it)
            for k in ["1", "2"] {
                let text = format!("module\n{first} Dep.All\n");
                write(&ws.join(format!("M/{kept}{k}.lean")), &text)?;
            }
            for (way, second) in WAYS {
                let text = format!(
                    "module\n{first} Dep.All\n{second} Dep.X\nimport M.{kept}1\nimport M.{kept}2\n{ASKS}"
                );
                write(&ws.join(format!("M/Then{way}.lean")), &text)?;
            }
            let built = run_in(&ws, lake, &["build"], env)?;
            let told = told(&built.out);
            // (each way shows some of it, and hides some: else this says nothing)
            for (way, _) in WAYS {
                let of = format!("M/Then{way}.lean:");
                if side == "stock" && told.keys().filter(|at| at.starts_with(&of)).count() < 5 {
                    return Err(format!("stock Lean says little of {of} {built:?}"));
                }
            }
            Ok(told)
        };
        let stock = said("stock", &[REFERENCE, sysroot])?;
        let kept_log = scratch.join(format!("kept-{kept}.log"));
        let log = format!("env-loader={}", kept_log.display());
        let slean = said("slean", &[sysroot, ("SLEAN_LOG", &log)])?;
        let places = stock.keys().chain(slean.keys());
        let places: std::collections::BTreeSet<&String> = places.collect();
        for at in places {
            let (a, b) = (stock.get(at), slean.get(at));
            if a != b {
                wrong.push(format!(
                    "behind `{first} Dep.All`: {at}: stock Lean says {a:?}, slean {b:?}"
                ));
            }
        }
        // (and it's about imports that went on from the kept one's walk)
        let log = std::fs::read_to_string(&kept_log)
            .map_err(|e| format!("{}: {e}", kept_log.display()))?;
        let began = log.lines().filter(|l| {
            l.starts_with("read from base ") || l.contains("walk does not start this import")
        });
        if began.count() < WAYS.len() {
            wrong.push(format!(
                "behind `{first} Dep.All`: not all began where the kept import ended:\n{log}"
            ));
        }
    }
    Ok(wrong)
}
