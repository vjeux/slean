-- lean_exe: supportInterpreter = true
import Lean
/-!
A folder that has a toolchain in it goes as a whole by `IO.FS.removeDirAll`, and nothing outside of it (spec 017 FR45). slean has Lean's
library in one file, and Lean code that lists `lib/lean` finds the modules' files there all the same. For half a day of Dec 28, 2026,
between two releases, `removeDirAll` went by that list: it wanted to delete `Init.olean`, which is no file, and stopped with an error.

The toolchain's `lib/lean` is copied as links here (`cp -rs`), so that what's there is what the toolchain has, and what a link leads to has
to stay.
-/
open Lean System

def main : IO Unit := do
  if Platform.isWindows then return
  let lib ← getLibDir (← findSysroot)
  let top ← IO.FS.createTempDir
  let kept := top / "kept"
  let tree := top / "tree"
  let copy := tree / "toolchain" / "lib" / "lean"
  IO.FS.createDirAll kept
  IO.FS.writeFile (kept / "file") "kept"
  IO.FS.createDirAll (tree / "toolchain" / "lib")
  let run (cmd : String) (args : Array String) : IO Unit := do
    let out ← IO.Process.output { cmd, args }
    unless out.exitCode == 0 do throw <| IO.userError s!"{cmd}: {out.stderr}"
  run "cp" #["-rs", (← IO.FS.realPath lib).toString, copy.toString]
  -- a link out of the tree, and one to nothing
  run "ln" #["-s", kept.toString, (tree / "toolchain" / "link").toString]
  run "ln" #["-s", "nowhere", (copy / "Init.trace").toString]
  let there (path : FilePath) : IO String := return s!"{← path.pathExists}, a folder: {← path.isDir}"
  IO.println s!"Init of the copy: {← there (copy / "Init")}; Init.olean: {← there (copy / "Init.olean")}"
  IO.println s!"more than 15,000 files and folders: {decide ((← copy.walkDir).size > 15000)}"
  -- a folder below one of the library's, and a file in it
  let new := copy / "Init" / "New" / "Deep"
  IO.FS.createDirAll new
  IO.FS.writeFile (new / "file") "new"
  IO.println s!"made below Init: {← there new}, {← IO.FS.readFile (new / "file")}"
  IO.FS.removeDirAll (copy / "Init" / "New")
  IO.println s!"and removed: {← there new}; Init: {← there (copy / "Init")}"
  let before := (← lib.walkDir).size
  IO.FS.removeDirAll tree
  IO.println s!"the tree, removed: {← there tree}"
  IO.println s!"beside it: {(← top.readDir).map (·.fileName)}, {← IO.FS.readFile (kept / "file")}"
  IO.println s!"the toolchain has all it had: {(← lib.walkDir).size == before}; Init.olean: {← there (lib / "Init.olean")}"
  match ← (IO.FS.removeDirAll tree).toBaseIO with
  | .ok _ => IO.println "nothing to remove, and no error"
  | .error e => IO.println s!"once more: {(toString e).replace top.toString "TOP"}"
  IO.FS.removeDirAll top
