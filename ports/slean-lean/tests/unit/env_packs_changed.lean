import Lean
/-!
`env_packs_changed.lean DIR make|ask` (spec 044 FR22): each way in which a build can change where a module lies and what's there, while a program imports it. An import takes `N.A`, and has a long way
to `M.X`, which imports `N.Y`. When it's under way seven others ask for `N.Y`, or nobody does; and then a build changes `N.Y` in that way, and puts a new `M.X` there. The walk comes to `M.X` first, and
then to `N.Y`. So an import that has the new `M.X` has the new `N.Y`, whatever anybody was told of it before, the import itself too, which knows the package's pack and what the directory `N` has.
And where the package's pack is put there again it has `N.A`, which it took from the one before, of the same version as `N.Y`.
-/
open Lean System

def version (n : Nat) (imports : List Name) : ModuleData :=
  { isModule := false, imports := (imports.map fun i => ({ module := i } : Import)).toArray, constNames := #[], constants := #[], extraConstNames := #[.num `version n], entries := #[] }

def versionOf (env : Environment) (m : Name) : Option Nat := do
  let #[.num _ n] := env.header.moduleData[(← env.getModuleIdx? m).toNat]!.extraConstNames | none
  return n

/-- `DIR/chain` leads to `M.X`; `DIR/n/N.A.olean`, `DIR/n/M.X.olean` and `DIR/n/N.Y.olean` are the version `n` of the three. -/
def make (dir : FilePath) : IO Unit := do
  let deep := 1000
  let d (i : Nat) := Name.mkSimple s!"D{i}"
  IO.FS.createDirAll (dir / "chain")
  for i in [0:deep] do
    let next := if i + 1 == deep then `M.X else d (i + 1)
    saveModuleData (dir / "chain" / s!"D{i}.olean") (d i) (version 0 (if i == 0 then [`N.A, next] else [next]))
  for n in [0:2] do
    IO.FS.createDirAll (dir / toString n)
    saveModuleData (dir / toString n / "N.A.olean") `N.A (version n [])
    saveModuleData (dir / toString n / "N.Y.olean") `N.Y (version n [])
    saveModuleData (dir / toString n / "M.X.olean") `M.X (version n [`N.Y])

/-- `file` is put there with one rename: the version `n` of what `of` names, or nothing in it. -/
abbrev Put := (file : String) → (n : Nat) → (of : String) → IO Unit

def own := "N/Y.slean"
def files := "N/Y.olean"
def package := "core.slean"

/-- Where `N.Y` lies before, and what the build does. -/
structure Way where
  name : String
  before : Put → IO Unit
  build : Put → (remove : String → IO Unit) → IO Unit
  /-- `M.X` lies in its package's pack. -/
  inPackage : Bool := false
  /-- `N.A` and `N.Y` lie in one pack, before and after. -/
  together : Bool := false

def ways : List Way := [
  { name := "its own pack is put there again", before := fun put => put own 0 "N.Y.slean", build := fun put _ => put own 1 "N.Y.slean" },
  { name := "it gets its first own pack", before := fun put => put package 0 "N.package", build := fun put _ => put own 1 "N.Y.slean" },
  { name := "its own pack goes, and its package's is newer", before := fun put => do put package 1 "N.package"; put own 0 "N.Y.slean", build := fun _ remove => remove own },
  { name := "it's hidden, and built then", before := fun put => put package 0 "N.package", build := fun put _ => do put own 1 ""; put own 1 "N.Y.slean" },
  { name := "its package's pack is put there again", before := fun put => put package 0 "N.package", build := fun put _ => put package 1 "N.package", together := true },
  { name := "both packages' packs are", before := fun put => put package 0 "N.package", build := fun put _ => put package 1 "N.package", inPackage := true, together := true },
  { name := "its files come in place of its pack", before := fun put => put own 0 "N.Y.slean", build := fun put remove => do put files 1 "N.Y.olean"; remove own },
  { name := "its pack comes in place of its files", before := fun put => put files 0 "N.Y.olean", build := fun put remove => do put own 1 "N.Y.slean"; remove files }]

unsafe def imports (m : Name) : IO (Except IO.Error Environment) := (importModules #[{ module := m }] {}).toBaseIO

unsafe def ask (dir : FilePath) (rounds : Nat) : IO Unit := IO.FS.withTempDir fun tmp => do
  let of (w : Way) (others r : Nat) := tmp / s!"{w.name}, {others}, {r}"
  let put (lib : FilePath) (file : String) (n : Nat) (of : String) : IO Unit := do
    IO.FS.writeBinFile (lib / "new") (← if of.isEmpty then pure .empty else IO.FS.readBinFile (dir / toString n / of))
    IO.FS.rename (lib / "new") (lib / file)
  let putX (w : Way) (at_ : FilePath) (n : Nat) := if w.inPackage then put (at_ / "ms") package n "M.package" else put (at_ / "ms") "M/X.slean" n "M.X.slean"
  for w in ways do
    for others in [0, 7] do
      for r in [0:rounds] do
        let at_ := of w others r
        IO.FS.createDirAll (at_ / "ms" / "M")
        IO.FS.createDirAll (at_ / "ns" / "N")
        w.before (put (at_ / "ns"))
        unless ← (at_ / "ns" / package).pathExists do IO.FS.writeBinFile (at_ / "ns" / "N" / "A.olean") (← IO.FS.readBinFile (dir / "0" / "N.A.olean"))
        putX w at_ 0
  -- (what a directory has may be believed once it was left alone for a while)
  IO.sleep 3200
  for w in ways do
    for others in [0, 7] do
      let mut newer := 0
      let mut two := 0
      let mut all : Std.TreeMap String Nat := {}
      for r in [0:rounds] do
        let at_ := of w others r
        searchPathRef.set [dir / "chain", at_ / "ms", at_ / "ns"]
        let it ← IO.asTask (prio := .dedicated) (imports `D0)
        IO.sleep 1
        let asked ← (List.range others).mapM fun _ => IO.asTask (prio := .dedicated) (imports `N.Y)
        for a in asked do discard <| IO.ofExcept (← IO.ofExcept a.get)
        w.build (put (at_ / "ns")) (IO.FS.removeFile <| at_ / "ns" / ·)
        putX w at_ 1
        let what := match ← IO.ofExcept it.get with
          | .error _ => "an error"
          | .ok env => s!"{versionOf env `M.X}, {versionOf env `N.Y}, {versionOf env `N.A}"
        if what.startsWith "(some 1), (some 0)" then newer := newer + 1
        if w.together && (what.endsWith "(some 1), (some 0)" || what.endsWith "(some 0), (some 1)") then two := two + 1
        all := all.alter what (some <| ·.getD 0 + 1)
      IO.println s!"{w.name}, asked for by {others} others: {newer} of {rounds} have a newer M.X over an older N.Y, {two} two versions of a package: {all.toList}"

unsafe def main (args : List String) : IO Unit := do
  let [dir, what] := args | throw <| IO.userError "DIR make|ask"
  if what == "make" then make dir else ask dir 8
