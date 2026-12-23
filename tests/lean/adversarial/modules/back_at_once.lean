-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 044 FR22): a module's file is deleted, looked for, and put
back at once, many times in one process: its directory then often has the time it had when the module was
looked for and not found, a file system's clock moving in steps. Each import sees whether the file is there,
and what it holds.
-/
open Lean

namespace Back

/-- Version `n` of the module: one constant, `backValue : Nat := n`. -/
def dataOf (n : Nat) : ModuleData :=
  let d : ConstantInfo := .defnInfo {
    name := `backValue, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n
    hints := .regular 1, safety := .safe }
  { isModule := false, imports := #[{ module := `Init.Prelude }], constNames := #[d.name]
    constants := #[d], extraConstNames := #[], entries := #[] }

/-- The value an import of the module in `dir` gives now, `none` without a module. -/
unsafe def look (dir : System.FilePath) : IO (Option Nat) := do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  try
    withImportModules #[{ module := `BackAtOnce }] {} fun env => do
      let value := ((env.find? `backValue).bind (·.value?)).bind (·.rawNatLit?)
      -- stock Lean's `findOLean` keeps names that lie in the files freed next: under another search
      -- path it forgets them
      searchPathRef.set saved
      discard <| findOLean `Init
      return value
  catch _ => return none
  finally searchPathRef.set saved

unsafe def rounds (n : Nat) : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "BackAtOnce.olean"
  let versions ← [1, 2].mapM fun v => do
    let f := dir / s!"{v}.olean"
    saveModuleDataParts `BackAtOnce #[(f, dataOf v)]
    IO.FS.readBinFile f
  let mut (there, gone) := (0, 0)
  for i in [0:n] do
    let v := i % 2
    IO.FS.writeBinFile file versions[v]!
    if (← look dir) != some (v + 1) then there := there + 1
    IO.FS.removeFile file
    if (← look dir) != none then gone := gone + 1
  IO.println s!"{there} wrong imports of a file put back, {gone} of a file gone"

end Back

#eval Back.rounds 200
