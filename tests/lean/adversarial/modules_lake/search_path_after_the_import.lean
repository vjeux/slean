import Lean
/-!
Module files that a program makes, changes and removes while its file is checked: what the search path and the
readers of module files say of them is what is there now, not what the file's import found.
-/
open Lean System

def look (dir : FilePath) (sp : Lean.SearchPath) : IO Unit := do
  let short (p : Option FilePath) : String :=
    match p with
    | some p => p.toString.replace dir.toString "<dir>"
    | none => "none"
  for m in [`Foo, `Foo.Bar, `Gone] do
    let root ← sp.findRootWithExt "olean" m
    let any ← sp.findWithExt "olean" m
    let file ← sp.findModuleWithExt "olean" m
    IO.println s!"{m}: {short root} {short any} {short file}"
  let all ← sp.findAllWithExt "olean"
  IO.println s!"all: {(all.map (short ∘ some)).qsort (· < ·)}"

#eval IO.FS.withTempDir fun dir => do
  let dir ← IO.FS.realPath dir
  let sp : Lean.SearchPath := [dir, dir / "second"]
  look dir sp
  IO.println "a file is made"
  IO.FS.writeFile (dir / "Foo.olean") "x"
  look dir sp
  IO.println "a directory with one"
  IO.FS.createDirAll (dir / "Foo")
  IO.FS.writeFile (dir / "Foo" / "Bar.olean") "x"
  look dir sp
  IO.println "the first is removed"
  IO.FS.removeFile (dir / "Foo.olean")
  look dir sp
  IO.println "and the directory"
  IO.FS.removeDirAll (dir / "Foo")
  look dir sp
  IO.println "one in the second place"
  IO.FS.createDirAll (dir / "second" / "Gone")
  look dir sp

/-- A module file with the one axiom `k : n`. -/
def save (f : FilePath) (n : Nat) : IO Unit := do
  let c : ConstantInfo := .axiomInfo { name := `k, levelParams := [], type := mkRawNatLit n, isUnsafe := false }
  saveModuleData f `Mod
    { isModule := false, imports := #[], constNames := #[`k], constants := #[c], extraConstNames := #[], entries := #[] }

def read (f : FilePath) : IO Unit := do
  let (d, _) ← readModuleData f
  IO.println s!"{d.constNames} {d.constants.map (·.type)}"

#eval IO.FS.withTempDir fun dir => do
  let f := dir / "Mod.olean"
  save f 1; read f; read f
  save f 2; read f
  save f 3; read f
  IO.FS.removeFile f
  try read f catch e => IO.println (e.toString.replace dir.toString "<dir>")
  save f 4; read f

-- Files made one by one and each asked for at once, while another thread of the program imports.
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  IO.FS.withTempDir fun dir => do
    let done ← IO.mkRef false
    let imports ← IO.asTask (prio := .dedicated) do
      try
        for _ in [0:4] do discard <| importModules #[{ module := `Lean }] {}
      finally done.set true
    let sp : Lean.SearchPath := [dir]
    let mut (asked, missed) := (0, 0)
    while !(← done.get) do
      let m := Name.mkSimple s!"M{asked}"
      IO.FS.writeFile (dir / s!"{m}.olean") "x"
      if (← sp.findModuleWithExt "olean" m).isNone then missed := missed + 1
      asked := asked + 1
    IO.ofExcept imports.get
    IO.println s!"asked while importing: {decide (asked > 0)}, missed: {missed}"
