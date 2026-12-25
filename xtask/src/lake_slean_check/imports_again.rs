//! Step 126 (spec 044 FR19): a module whose import extends one that Lake's process keeps gives an extension what `lean`
//! gives it: `addImportedFn` runs before the environment can keep values with its import (`finalizeImport` makes the
//! realization context last), so that asking for one there fails, and works in the module. And an import that is kept is
//! looked through for what no two modules may share without reading everything in it.

use super::{REFERENCE, run_in, write};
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
