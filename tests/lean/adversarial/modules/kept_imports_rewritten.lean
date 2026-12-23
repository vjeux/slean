-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 011 FR32, spec 003 FR17): one process makes the same import
again and again, as an environment that lives as long as the process (`leakEnv`, which slean keeps and
gives again) or not, and frees it or not, while the module's file is rewritten in place between the imports,
renamed over and emptied. Each import sees what the file holds then, by its constants and by the kernel.
-/
open Lean

namespace KeptImports

def defn (name : Name) (value : Nat) : ConstantInfo := .defnInfo {
  name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit value
  hints := .regular 1, safety := .safe }

/-- A module that imports `imp` and holds `constants`, natural numbers. -/
def dataOf (constants : Array (Name × Nat)) (imp : Name := `Init) : ModuleData :=
  { isModule := false, imports := #[{ module := imp }], constNames := constants.map (·.1)
    constants := constants.map fun (n, v) => defn n v, extraConstNames := #[], entries := #[] }

def version (n : Nat) : ModuleData := dataOf #[(`keptValue, n * 100 + 11), (.mkSimple s!"kept{n}", n)]

/-- What an import of `mod` holds now. -/
unsafe def look (mod : Name) (leak free : Bool) (what : String) : IO Unit := do
  let saved ← searchPathRef.get
  enableInitializersExecution
  try
    let env ← importModules #[{ module := mod }] {} (leakEnv := leak) (loadExts := leak)
    let value := ((env.find? `keptValue).bind (·.value?)).bind (·.rawNatLit?)
    let own := (List.range 5).filter fun n => (env.find? (.mkSimple s!"kept{n}")).isSome
    let kernel := [1, 2, 3].filter fun n =>
      let d := .thmDecl {
        name := `KeptImports.t, levelParams := []
        type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `keptValue) (mkRawNatLit (n * 100 + 11))
        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit (n * 100 + 11)) }
      (env.addDeclCore 200000000 1000 d none).toOption.isSome
    IO.println s!"{what}: value {value}, version {own}, by the kernel {kernel}"
    -- stock Lean's `findOLean` keeps names that lie in the files freed next: under another search
    -- path (without the modules' directory) it forgets them
    searchPathRef.set (saved.drop 1)
    discard <| findOLean `Init
    if free then env.freeRegions
  catch e => IO.println s!"{what}: {(toString e).takeWhile (· != '\'')}"
  searchPathRef.set saved

unsafe def rewritten (leak free : Bool) : IO Unit := IO.FS.withTempDir fun dir => do
  IO.println s!"leakEnv {leak}, freed {free}"
  let file := dir / "KeptModule.olean"
  let versions ← [1, 2, 3].mapM fun n => do
    saveModuleDataParts `KeptModule #[(dir / s!"{n}", version n)]
    IO.FS.readBinFile (dir / s!"{n}")
  let write (n : Nat) : IO Unit := IO.FS.writeBinFile file versions[n - 1]!
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  let look := look `KeptModule leak free
  write 1
  look "1"
  look "again"
  write 2
  look "2 in place"
  write 3
  look "3 in place, at once"
  look "again"
  IO.sleep 3200
  look "a while after"
  write 1
  look "1 in place"
  IO.FS.writeBinFile (dir / "new") versions[1]!
  IO.FS.rename (dir / "new") file
  look "2 renamed over"
  searchPathRef.set saved

/-- One of two modules is emptied once their environments were freed, and put back. -/
unsafe def emptied : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  let a := dir / "KeptModuleA.olean"
  saveModuleDataParts `KeptModuleA #[(a, dataOf #[(`kept1, 1)])]
  saveModuleDataParts `KeptModuleB #[(dir / "KeptModuleB.olean", dataOf #[(`kept2, 2)] `KeptModuleA)]
  look `KeptModuleA true true "A"
  look `KeptModuleA true true "A again"
  let bytes ← IO.FS.readBinFile a
  IO.FS.writeFile a ""
  look `KeptModuleA true true "A emptied"
  look `KeptModuleB true true "B, A emptied"
  IO.FS.writeBinFile a bytes
  look `KeptModuleB true true "B, A back"
  searchPathRef.set saved

end KeptImports

#eval KeptImports.rewritten true false
#eval KeptImports.rewritten true true
#eval KeptImports.rewritten false true
#eval KeptImports.emptied
