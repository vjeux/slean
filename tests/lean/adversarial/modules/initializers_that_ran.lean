-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 044 FR18): which modules' initializers an import runs, and what it notes of that. A module of Lean's own library
has a native initializer, which ran as the process began: an import has nothing more to do for it, and doesn't list it in `interpretedModInits`. A module of a
program's own has none: it's listed, whether it has something to initialize or not, and what it initializes runs once. All this is imported twice, as by a
file of the module system and as by another one, for its run time and for its compile time: slean passes over what it knows of from the time before.
-/
open Lean

/-- How often the initializer of `Own.Counts` ran. -/
def timesRun (dir : System.FilePath) : IO Nat := do
  if ← (dir / "ran").pathExists then return (← IO.FS.readFile (dir / "ran")).length else return 0

unsafe def imported (mods : Array Import) (level : OLeanLevel) : IO String := do
  enableInitializersExecution
  let before := (← interpretedModInits.get).toList
  let said ← try
      let env ← importModules mods {} (loadExts := true) (level := level)
      pure s!"{decide (env.header.moduleNames.size > 0)}"
    catch e => pure s!"error: {e}"
  let new := (← interpretedModInits.get).toList.filter (!before.contains ·)
  return s!"{said}, new: {new}"

/-- The modules of a program's own, compiled by `lean`. -/
def modules (dir : System.FilePath) : List (Name × String) := [
  (`Own.Plain, "module\npublic import Init.Data.List.Basic\npublic def plain : Nat := 3\n"),
  (`Own.Counts, s!"import Lean.Data.Name\nimport Own.Plain\ninitialize do\n  let h ← IO.FS.Handle.mk {repr (dir / "ran").toString} .append\n  h.putStr \"x\"\n"),
  (`Own.Above, "import Own.Counts\ndef above : Nat := plain\n")]

unsafe def main : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.createDirAll (dir / "Own")
  let lean := (← findSysroot) / "bin" / "lean"
  for (name, text) in modules dir do
    let file := (modToFilePath dir name "lean")
    IO.FS.writeFile file text
    let out ← IO.Process.output {
      cmd := lean.toString, args := #["-R", dir.toString, "-o", (file.withExtension "olean").toString, file.toString], env := #[("LEAN_PATH", dir.toString)] }
    unless out.exitCode == 0 do throw <| .userError s!"{name}: {out.stdout}{out.stderr}"
  (← IO.FS.Handle.mk (dir / "ran") .write).flush
  initSearchPath (← findSysroot) [dir]
  for round in [1, 2] do
    for mods in [[`Init.Prelude], [`Lean.Data.Name], [`Own.Plain], [`Init.Prelude, `Own.Above]] do
      for level in [OLeanLevel.private, .exported] do
        for isMeta in [false, true] do
          let mods := mods.toArray.map fun m => ({ module := m, isMeta } : Import)
          IO.println s!"{round} {mods} {repr level}: {← imported mods level}, the block ran {← timesRun dir} times"
#eval main
