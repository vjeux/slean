-- check-output
import Lean
/-!
Adversarial module test (spec 006 FR16, spec 011 FR32, spec 003 FR17): one process imports a module
again and again (`withImportModules`, which frees what it read) while its file is replaced between
the imports, in each way a file is: renamed over, rewritten in place, rewritten in place with the size
and the modification time it had, with a longer or a shorter version, rewritten and read many times
within one tick of the file system's clock, emptied, deleted, and the first version back. The versions are laid out alike. Each import sees what
the file holds then, by its constants and by the kernel, never what it held at an earlier import.
-/
open Lean

namespace Replaced

def lit (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit n)
    (mkApp (mkConst ``instOfNatNat) (mkRawNatLit n))

/-- Version `n` of the module: `replacedValue : Nat := n11`, a name of its own, and `more` other
constants. -/
def dataOf (n : Nat) (more : Nat := 0) : ModuleData :=
  let defn (name : Name) (value : Expr) : ConstantInfo := .defnInfo {
    name, levelParams := [], type := mkConst ``Nat, value, hints := .regular 1, safety := .safe }
  let constants := #[defn `replacedValue (lit (n * 100 + 11)), defn (.mkSimple s!"replaced{n}") (lit n)] ++
    (Array.range more).map fun i => defn (.mkSimple s!"more{i}") (lit i)
  { isModule := false, imports := #[{ module := `Init }], constNames := constants.map (·.name)
    constants, extraConstNames := #[], entries := #[] }

def accepted (env : Environment) (n : Nat) : Bool :=
  let d := .thmDecl {
    name := `Replaced.t, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `replacedValue) (lit n)
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (lit n) }
  (env.addDeclCore 200000000 1000 d none).toOption.isSome

/-- `file` written in place with one version after another, each of the same size, and read at once,
many times within one tick of the clock, so that its change time may be what it was at the last read:
how many reads were wrong, by the value they hold or by the kernel. Some regions are not freed. -/
unsafe def hurried (env : Environment) (dir : System.FilePath) : IO Unit := do
  let file := dir / "Hurried.olean"
  let ns := [1, 2, 3]
  let versions ← ns.mapM fun n => do
    let file := dir / s!"hurried{n}.olean"
    saveModuleDataParts `Hurried #[(file, dataOf n)]
    IO.FS.readBinFile file
  let mut wrong := (0, 0)
  for i in [0:900] do
    let (n, bytes) := (ns.zip versions)[(i * i + i / 7) % 3]!
    IO.FS.writeBinFile file bytes
    let (m, region) ← readModuleData file
    let some e := (m.constants[0]?).bind (·.value?) | throw <| IO.userError "no value"
    if e.appFn!.appArg!.rawNatLit? != some (n * 100 + 11) then wrong := (wrong.1 + 1, wrong.2)
    let is (n : Nat) : Bool :=
      let d := .thmDecl {
        name := `Replaced.t, levelParams := []
        type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (lit n)
        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (lit n) }
      (env.addDeclCore 200000000 1000 d none).toOption.isSome
    if ns.filter (fun n => is (n * 100 + 11)) != [n] then wrong := (wrong.1, wrong.2 + 1)
    unless i % 10 == 0 do region.free
  IO.println s!"in a hurry: {wrong.1} wrong values, {wrong.2} wrong verdicts"

/-- What an import of the module in `dir` holds now. -/
unsafe def look (dir : System.FilePath) (what : String) : IO Unit := do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  try
    withImportModules #[{ module := `ReplacedVersion }] {} fun env => do
      let value := ((env.find? `replacedValue).bind (·.value?)).bind (·.appFn!.appArg!.rawNatLit?)
      let own := [1, 2, 3].filter fun n => (env.find? (.mkSimple s!"replaced{n}")).isSome
      let more := (List.range 200).countP fun i => (env.find? (.mkSimple s!"more{i}")).isSome
      let kernel := [1, 2, 3].filter fun n => accepted env (n * 100 + 11)
      IO.println s!"{what}: value {value}, version {own}, {more} more, by the kernel {kernel}"
      -- stock Lean's `findOLean` keeps names that lie in the files freed next: under another search
      -- path it forgets them
      searchPathRef.set saved
      discard <| findOLean `Init
  catch e =>
    IO.println s!"{what}: {(toString e).takeWhile (fun c => c != '\'' && c != ':')}"
  searchPathRef.set saved

def touch (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := "touch", args }
  unless out.exitCode == 0 do throw <| IO.userError out.stderr

unsafe def replaced : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "ReplacedVersion.olean"
  let version (n : Nat) := dir / s!"{n}.olean"
  for n in [1, 2, 3] do
    saveModuleDataParts `ReplacedVersion #[(version n, dataOf n)]
    -- the same version, longer
    saveModuleDataParts `ReplacedVersion #[(version (n * 10), dataOf n 200)]
  let write (n : Nat) : IO Unit := do IO.FS.writeBinFile file (← IO.FS.readBinFile (version n))
  -- past the file system's tick, and long enough for the file's times to tell of a later change
  let settle : IO Unit := IO.sleep 60
  let settleLong : IO Unit := IO.sleep 3200
  write 1
  settleLong
  look dir "written, 1"
  look dir "again"
  IO.FS.writeBinFile (dir / "new") (← IO.FS.readBinFile (version 2))
  IO.FS.rename (dir / "new") file
  look dir "renamed over, 2"
  settle
  look dir "again"
  look dir "again"
  write 1
  look dir "rewritten in place, 1"
  settle
  look dir "again"
  touch #["-r", file.toString, (dir / "times").toString]
  write 2
  touch #["-r", (dir / "times").toString, file.toString]
  look dir "rewritten in place, its size and time kept, 2"
  settleLong
  look dir "again"
  look dir "again"
  for n in [1, 2, 3, 1, 2, 3] do
    write n
    look dir s!"rewritten at once, {n}"
  settle
  look dir "again"
  for n in [10, 2, 30, 20, 3] do
    write n
    look dir s!"longer or shorter at once, {n}"
    settle
    look dir "again"
  IO.FS.writeFile file ""
  write 1
  look dir "emptied and written at once, 1"
  settle
  IO.FS.writeFile file ""
  look dir "emptied"
  write 2
  look dir "written again, 2"
  IO.FS.removeFile file
  look dir "deleted"
  settle
  write 1
  settle
  look dir "the first back, 1"
  -- emptied while what was read from it is still around
  IO.FS.writeFile file ""

end Replaced

#eval Replaced.replaced
#eval show CoreM Unit from do
  let env ← getEnv
  let dir ← IO.FS.createTempDir
  try Replaced.hurried env dir finally IO.FS.removeDirAll dir
theorem Replaced.after (n : Nat) : n + 0 = n := by simp
