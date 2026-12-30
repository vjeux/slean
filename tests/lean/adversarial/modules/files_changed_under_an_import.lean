-- check-output
import Lean
/-!
Adversarial module test (spec 044 FR22, spec 017 FR82): each way in which a build can change the files of a module while a program imports it. An import has a long way to `P.X`, which imports `P.Y`. When it's
under way seven others ask for `P.Y`, or nobody does; and then a build changes `P.Y` in that way, and puts a new `P.X` there. Lean's walk comes to `P.X` first, and then to `P.Y`. So an import that has the
new `P.X` has the new `P.Y`, or the error that the new one gives, whatever anybody was told of it before.
-/
open Lean System

namespace FilesChangedUnderAnImport

/-- A module of the version `n`; one that `isModule` has the server's and the private part, too. -/
def version (n : Nat) (imports : List Name) (isModule := false) : ModuleData :=
  { isModule, imports := (imports.map fun i => ({ module := i } : Import)).toArray, constNames := #[], constants := #[], extraConstNames := #[.num `version n], entries := #[] }

def versionOf (env : Environment) (m : Name) : Option Nat := do
  let #[.num _ n] := env.header.moduleData[(← env.getModuleIdx? m).toNat]!.extraConstNames | none
  return n

/-- `d` is put there with one rename, as `file`. -/
def put (dir : FilePath) (m : Name) (file : String) (d : ModuleData) : IO Unit := do
  saveModuleDataParts m #[(dir / "new", d)]
  IO.FS.rename (dir / "new") (dir / file)

def y (dir : FilePath) (n : Nat) (part := "olean") (isModule := false) : IO Unit := put (dir / "P") `P.Y s!"Y.{part}" (version n [] isModule)
def x (dir : FilePath) (n : Nat) : IO Unit := put (dir / "P") `P.X "X.olean" (version n [`P.Y])
def remove (dir : FilePath) (part : String) : IO Unit := IO.FS.removeFile (dir / "P" / s!"Y.{part}")

/-- The files of `P.Y` before, and what the build does. -/
structure Way where
  name : String
  before : FilePath → IO Unit := (y · 0)
  build : FilePath → IO Unit := (y · 1)

def inParts (dir : FilePath) (n : Nat) : IO Unit := ["olean.private", "olean.server", "olean"].forM (y dir n · true)
def withCode (dir : FilePath) (n : Nat) : IO Unit := ["ir", "ir.sig", "olean"].forM (y dir n ·)

def ways : List Way := [
  { name := "put there again" },
  { name := "removed, and put there again", build := fun d => do remove d "olean"; y d 1 },
  -- (as by a copy over it: the same file, with the same length)
  { name := "written in place"
    build := fun d => do
      y d 1 "next"
      let h ← IO.FS.Handle.mk (d / "P" / "Y.olean") .readWrite
      h.write (← IO.FS.readBinFile (d / "P" / "Y.next"))
      h.flush },
  { name := "put there for the first time", before := fun _ => pure () },
  { name := "gone", build := (remove · "olean") },
  { name := "it gets code", build := (withCode · 1) },
  { name := "it has no code any more", before := (withCode · 0), build := fun d => do remove d "ir.sig"; remove d "ir"; y d 1 },
  { name := "in parts from now on", build := (inParts · 1) },
  { name := "in parts no more", before := (inParts · 0), build := fun d => do y d 1; remove d "olean.server"; remove d "olean.private" }]

unsafe def imports (m : Name) : IO (Except IO.Error Environment) := (importModules #[{ module := m }] {}).toBaseIO

unsafe def go (deep rounds : Nat) : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  let d (i : Nat) := Name.mkSimple s!"D{i}"
  IO.FS.createDirAll (dir / "chain")
  for i in [0:deep] do put (dir / "chain") (d i) s!"D{i}.olean" (version 0 [if i + 1 == deep then `P.X else d (i + 1)])
  let of (w : Way) (others r : Nat) := dir / s!"{w.name}, {others}, {r}"
  for w in ways do
    for others in [0, 7] do
      for r in [0:rounds] do
        IO.FS.createDirAll (of w others r / "P")
        w.before (of w others r)
        x (of w others r) 0
  -- (what a directory has may be believed once it was left alone for a while)
  IO.sleep 3200
  for w in ways do
    for others in [0, 7] do
      let mut newer := 0
      let mut all : Std.TreeMap String Nat := {}
      for r in [0:rounds] do
        searchPathRef.set (dir / "chain" :: of w others r :: saved)
        let it ← IO.asTask (prio := .dedicated) (imports (d 0))
        IO.sleep 1
        let asked ← (List.range others).mapM fun _ => IO.asTask (prio := .dedicated) (imports `P.Y)
        for a in asked do discard <| IO.ofExcept a.get
        w.build (of w others r)
        x (of w others r) 1
        let what := match ← IO.ofExcept it.get with
          | .error _ => "an error"
          | .ok env => s!"{versionOf env `P.X}, {versionOf env `P.Y}"
        if what == "(some 1), (some 0)" then newer := newer + 1
        all := all.alter what (some <| ·.getD 0 + 1)
      IO.println s!"{w.name}, asked for by {others} others: {newer} of {rounds} imports have the new P.X over the old P.Y"
      if (← IO.getEnv "SAYS_ALL").isSome then IO.println s!"    {all.toList}"
  searchPathRef.set saved

#eval go 1000 8

/-- What a program has of the two that goes through the imports by itself, after each of five builds. -/
unsafe def byItself : IO Unit := IO.FS.withTempDir fun dir => do
  let saved ← searchPathRef.get
  searchPathRef.set (dir :: saved)
  IO.FS.createDirAll (dir / "P")
  for n in [1:6] do
    y dir n
    x dir n
    let imports := #[{ module := `P.X }]
    let (_, s) ← (importModulesCore imports).run
    let env ← finalizeImport s imports {} (leakEnv := false) (loadExts := false)
    IO.println s!"build {n}: P.X {versionOf env `P.X}, P.Y {versionOf env `P.Y}"
  searchPathRef.set saved

#eval byItself

end FilesChangedUnderAnImport
