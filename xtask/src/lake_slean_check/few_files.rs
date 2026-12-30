//! Step 176 (spec 031 FR149): a build whose `lake` may have few files open, however it asks. Many modules import a file of their own and free it, few at once: what one of them leaves open
//! is there at the build's end, and with some for each there is no place for the last ones. (Whatever `xtask` starts has a login's limit, spec 004 FR98. `lake` raises that for itself, so
//! a build that kept three open files for each such module, for good, was right all the same: md-block, Dec 30, 2026, on 450 modules with 1,397 files open at the end.)

use super::left_tasks::run;
use super::write;
use std::path::Path;
use std::time::Duration;

const MODULES: usize = 60;
/// How many modules are built at once, whatever the machine has.
const AT_ONCE: (&str, &str) = ("LEAN_NUM_THREADS", "8");
/// How many files a process may have open, whatever it asks for. (Such a build has 83 open at the most, and 180 more where each module leaves three.)
const ALLOWED: &str = "--nofile=128:128";
/// A module whose function writes a module's file with one constant, imports that alone, and frees it. (Lean 4.37 finds the constant by the prefix trees that the file has.)
const FREES: &str = "import Lean
open Lean

def Files.small (n : Nat) : ModuleData where
  isModule := false
  imports := #[{ module := `Init.Prelude }]
  constNames := #[`kept]
  constants := #[.defnInfo {
    name := `kept, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n, hints := .regular 1, safety := .safe }]
  extraConstNames := #[]
  entries := #[]
  constTrie? := some (.ofArrays #[`kept] #[.defnInfo {
    name := `kept, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n, hints := .regular 1, safety := .safe }])
  extraConstTrie? := some (.ofArrays #[] #[])

unsafe def Files.freesUnsafe (n : Nat) : IO Unit := do
  let dir : System.FilePath := \".lake\" / \"own\" / s!\"{n}\"
  IO.FS.createDirAll dir
  let m := Name.mkSimple s!\"Kept{n}\"
  saveModuleData (dir / s!\"Kept{n}.olean\") m (small n)
  initSearchPath (← findSysroot) [dir]
  let env ← importModules #[{ module := m }] {}
  let is := ((env.find? `kept).bind (·.value?)).bind (·.rawNatLit?)
  unless is == some n do throw (IO.userError s!\"{is} for {n}\")
  env.freeRegions
@[implemented_by Files.freesUnsafe] opaque Files.frees (n : Nat) : IO Unit
";

/// What's wrong with the build in `ws` by `lake`.
pub(super) fn wrong(ws: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    write(
        &ws.join("lakefile.toml"),
        "name = \"files\"\ndefaultTargets = [\"Files\"]\n\n[[lean_lib]]\nname = \"Files\"\nglobs = [\"Files.+\"]\n",
    )?;
    write(&ws.join("Files/Frees.lean"), FREES)?;
    for m in 0..MODULES {
        let text = format!("import Files.Frees\n#eval Files.frees {m}\n");
        write(&ws.join(format!("Files/M{m}.lean")), &text)?;
    }
    let lake = lake.to_string_lossy();
    let (prlimit, limit) = (Path::new("prlimit"), Duration::from_secs(300));
    let (args, env) = ([ALLOWED, &lake, "build"], [sysroot, AT_ONCE]);
    let (code, out) = run(ws, &ws.join("log.txt"), prlimit, &args, &env, limit)?;
    let built = out.matches("] Built Files.M").count();
    if code == Some(0) && built == MODULES {
        return Ok(vec![]);
    }
    let last: Vec<&str> = out.lines().rev().take(20).collect();
    let last = last.into_iter().rev().collect::<Vec<_>>().join("\n");
    Ok(vec![format!(
        "exit {code:?}, {built} of {MODULES} modules built with 128 open files:\n{last}"
    )])
}
