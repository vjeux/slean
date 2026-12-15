import Lean
/-!
spec 017 FR20 (conflicting imports without the original): importing two modules that define the
same constant differently fails as Lean's `finalizeImport` does, with `throwAlreadyImported`'s
error naming the module imported second and the first module that defines the constant (even
for identical definitions); the same theorem twice is accepted (`subsumesInfo`). The modules
are compiled by a child `lean`, then imported here (Lake's tests/pkg/def_clash and
tests/pkg/module reach the same error).
-/
open Lean

def dir : System.FilePath := "already_imported_mods"

def compile (mod : String) (src : String) : IO Unit := do
  IO.FS.writeFile (dir / s!"{mod}.lean") src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-R", dir.toString, "-o", (dir / s!"{mod}.olean").toString, (dir / s!"{mod}.lean").toString]
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"compiling {mod}: {out.stderr}"

def tryImport (mods : Array Name) : IO Unit := do
  try
    let env ← importModules (mods.map ({ module := · })) {}
    IO.println s!"{mods}: imported, foo is {if env.contains `foo then "known" else "unknown"}"
  catch e =>
    IO.println s!"{mods}: {e}"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  compile "Other" "def other : Nat := 0\n"
  compile "FooA" "def foo : Nat := 1\n"
  compile "FooB" "def foo : Nat := 2\n"
  compile "FooA2" "def foo : Nat := 1\n"
  compile "ThmA" "theorem foo : 1 = 1 := rfl\n"
  compile "ThmB" "theorem foo : 1 = 1 := by rfl\n"
  let sp ← searchPathRef.get
  searchPathRef.set (dir :: sp)
  tryImport #[`FooA, `FooB]
  tryImport #[`Other, `FooA, `FooB]
  tryImport #[`FooB, `Other, `FooA]
  tryImport #[`FooA, `FooA2]
  tryImport #[`ThmA, `ThmB]
  tryImport #[`ThmA, `FooA]
  searchPathRef.set sp
