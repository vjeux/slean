-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 003 FR17, spec 017 FR28): an import that fails, one of its
modules missing, among others whose files are large and were never read before. The program then empties those files.
Nothing of the import's is reading them by then: slean was, checking them ahead of the import on
threads of its own, and died of a bus error.
-/
open Lean

namespace EmptiedAfterAFailedImport

def dataOf (constants : Nat) (imports : Array Import) : ModuleData :=
  { isModule := false, imports, constants := #[], extraConstNames := #[], entries := #[]
    constNames := (Array.range constants).map fun i => .num (.mkSimple s!"n{i}") i }

unsafe def failed : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  let mut failures := 0
  for r in [0:12] do
    let name (i : Nat) : Name := .mkSimple s!"Large{r}x{i}"
    let file (i : Nat) := dir / s!"Large{r}x{i}.olean"
    for i in [0:24] do
      saveModuleData (file i) (name i) (dataOf 20000 #[{ module := name (100 + i) }])
    let all := #[{ module := `NoSuchModule }] ++ (Array.range 24).map fun i => { module := name i }
    saveModuleData (dir / s!"All{r}.olean") (.mkSimple s!"All{r}") (dataOf 10 all)
    try withImportModules #[{ module := .mkSimple s!"All{r}" }] {} fun _ => pure ()
    catch _ => failures := failures + 1
    if r % 2 == 1 then IO.sleep (r % 5).toUInt32
    for i in [0:24] do IO.FS.writeFile (file i) ""
  IO.sleep 100
  searchPathRef.set saved
  IO.println s!"{failures} imports failed"

end EmptiedAfterAFailedImport

#eval EmptiedAfterAFailedImport.failed
theorem EmptiedAfterAFailedImport.after (n : Nat) : n + 0 = n := by simp
