-- check-output
-- lean_exe: supportInterpreter = true
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 003 FR17, spec 011 FR32): one process has several environments of one module at once, each of an import of its
own, and frees them one after the other. Those that it still has say what they said. Once it has freed the last one the module's file is its own to write over,
as often as it likes. Slean's environments of an unchanged file have it in memory once, and one that lives as long as the process is given again.
-/
open Lean

namespace FreedOneByOne

def defn (name : Name) (value : Nat) : ConstantInfo := .defnInfo {
  name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit value
  hints := .regular 1, safety := .safe }

/-- A module that holds `freedOne`, the number `n`. -/
def version (n : Nat) : ModuleData :=
  { isModule := false, imports := #[{ module := `Init.Prelude }], constNames := #[`freedOne], constants := #[defn `freedOne n]
    extraConstNames := #[], entries := #[] }

/-- What the environment says of `freedOne`, and which of three numbers it is by the kernel. -/
def says (env : Environment) : String :=
  let value := ((env.find? `freedOne).bind (·.value?)).bind (·.rawNatLit?)
  let kernel := [1, 2, 3].filter fun n =>
    let d := .thmDecl {
      name := `FreedOneByOne.t, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `freedOne) (mkRawNatLit n)
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n) }
    (env.addDeclCore 200000000 1000 d none).toOption.isSome
  s!"{value}, by the kernel {kernel}"

/-- Three environments of each version of the module, freed one after the other; `leak`: such as live as long as the process. -/
unsafe def oneByOne (leak : Bool) : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  let file := dir / "FreedOne.olean"
  let written (n : Nat) : IO ByteArray := do
    saveModuleDataParts `FreedOne #[(dir / s!"{n}", version n)]
    IO.FS.readBinFile (dir / s!"{n}")
  let versions ← [1, 2, 1, 3].mapM fun n => do return (n, ← written n)
  searchPathRef.set (dir :: saved)
  let get : IO Environment := do
    enableInitializersExecution
    importModules #[{ module := `FreedOne }] {} (leakEnv := leak) (loadExts := leak)
  for (n, bytes) in versions do
    IO.FS.writeBinFile file bytes
    let mut envs := [← get, ← get, ← get]
    repeat
      let env :: rest := envs | break
      IO.println s!"version {n}, {envs.length} left: {envs.map says}"
      -- stock Lean's `findOLean` keeps names that lie in the files freed next: under another search path it forgets them
      searchPathRef.set saved
      discard <| findOLean `Init
      searchPathRef.set (dir :: saved)
      env.freeRegions
      envs := rest
    IO.FS.writeFile file ""
    IO.println s!"version {n} is gone: {(← IO.FS.readFile file).length}"
  searchPathRef.set saved

unsafe def run : IO Unit := do
  for leak in [false, true] do
    IO.println s!"leakEnv {leak}"
    oneByOne leak

@[implemented_by run] opaque runSafe : IO Unit

end FreedOneByOne

#eval FreedOneByOne.runSafe

def main : IO Unit := do
  initSearchPath (← findSysroot)
  FreedOneByOne.runSafe
