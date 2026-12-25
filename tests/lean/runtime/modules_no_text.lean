import Lean
/-! spec 010 FR84, spec 002 FR45: a module whose name has a string that is no text. Its file is the one with those bytes, and no
other module's that reads like it. (In v4.33.1 a path whose last part begins with a byte that no character begins with has no file name, and gets
no extension: only a directory of that name counts as its package.) -/
open Lean
open System (FilePath)
axiom no (p : Prop) : p
@[noinline] def raw (l : List UInt8) : String := String.fromUTF8 (ByteArray.mk l.toArray) (no _)
def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
def path (l : List UInt8) : FilePath := ⟨raw l⟩
def said (p : Option FilePath) : String := toString (p.map fun p => bytes p.toString)
/-- `<FF>nd`, `a<FF>`, a character cut off, and one that is absolute. -/
def odd : List (List UInt8) := [[0xff, 0x6e, 0x64], [0x61, 0xff], [0xe2, 0x82], [0x2f, 0xff, 0x61]]

#eval odd.map fun l => said (modToFilePath "base" (.str (.str .anonymous "Lib") (raw l)) "olean")
#eval odd.map fun l => said (modToFilePath (path [0xfe]) (.str (.str .anonymous (raw l)) "M") (raw [0x78, 0xff]))
#eval odd.map fun l => said (modToFilePath "base" (.str .anonymous (raw l)) "")

#eval IO.FS.withTempDir fun dir => do
  -- `lib1` has a module `And`, `lib2` one that reads like it, `<FF>nd`, and a package with that name.
  for (lib, l) in [("lib1", [0x41, 0x6e, 0x64]), ("lib2", [0xff, 0x6e, 0x64])] do
    IO.FS.createDirAll (dir / lib / path (0x50 :: l))
    IO.FS.writeFile (dir / lib / path (l ++ [0x2e, 0x78])) ""
    IO.FS.writeFile (dir / lib / path (l ++ ".lean".toUTF8.data.toList)) ""
  let sp : Lean.SearchPath := [dir / "lib1", dir / "lib2"]
  let cut (p : Option FilePath) : String := said (p.map fun (p : FilePath) => ⟨p.toString.replace dir.toString "DIR"⟩)
  let one (l : List UInt8) : Name := .str .anonymous (raw l)
  for m in [one [0x41, 0x6e, 0x64], one [0xff, 0x6e, 0x64], one [0xfe, 0x6e, 0x64], one [0x50, 0xff, 0x6e, 0x64] ++ `M,
      one [0x50, 0xfe, 0x6e, 0x64] ++ `M] do
    IO.println s!"{cut (← sp.findWithExt "x" m)} {cut (← sp.findModuleWithExt "x" m)}"
    try IO.println (cut (some (← findLean sp m))) catch e =>
      IO.println s!"{bytes ((toString e).replace dir.toString "DIR")}"
  for (lib, l) in [("lib1", [0x41, 0x6e, 0x64]), ("lib2", [0xff, 0x6e, 0x64])] do
    IO.FS.removeDir (dir / lib / path (0x50 :: l))
    IO.FS.removeFile (dir / lib / path (l ++ [0x2e, 0x78]))
    IO.FS.removeFile (dir / lib / path (l ++ ".lean".toUTF8.data.toList))
