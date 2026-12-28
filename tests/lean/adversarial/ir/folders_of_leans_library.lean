-- lean_exe: supportInterpreter = true
import Lean
/-!
Lean's own library by its folders (spec 017 FR45). A program that lists `lib/lean` finds Lean's modules there, though slean
has them in one file: `readDir`, `walkDir`, `isDir`, `metadata`, `pathExists` and `realPath`. The first question is that of
`import-graph`, which comes with every Mathlib. Until Dec 27, 2026 it was told of no library at all, and `#find_home` and
`#import_diff` said "Could not find library for module `Init`".

What's no module's file isn't printed, since each toolchain has other libraries in C there, nor how large a part is, which
slean doesn't say. An `.ilean` it has as it is.
-/
open Lean System

def sorted (names : Array String) : List String :=
  (names.qsort (· < ·)).toList

def isModules (name : String) : Bool :=
  [".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean"].any (name.endsWith ·)

def said (act : IO String) : IO String := do
  match ← act.toBaseIO with
  | .ok answer => return answer
  | .error e => return s!"error: {e}"

def main : IO Unit := do
  let lib ← getLibDir (← findSysroot)
  let mut libraries := #[]
  for entry in ← lib.readDir do
    if entry.path.extension == some "olean" then
      libraries := libraries.push s!"{entry.path.fileStem.getD "?"}.olean"
    else if ← entry.path.isDir then
      libraries := libraries.push entry.fileName
  IO.println s!"libraries: {sorted libraries}"
  -- (a toolchain may be reached by a link)
  let real := (← IO.FS.realPath lib).toString
  let below (path : String) : String := (path.replace lib.toString "LIB").replace real "LIB"
  let mut names := #[]
  for path in ← lib.walkDir do
    if ← path.isDir then
      names := names.push s!"{below path.toString}/"
    else if isModules path.toString then
      names := names.push (below path.toString)
  let all := sorted names
  IO.println s!"{all.length} files and folders, {hash all}, the last of them {all.reverse.take 5}"
  let of := ["", "Init", "Init/Data/List", "Lake/Build", "Std/Data/HashMap/", "Init.olean", "Init/Data/List/Basic.olean.private",
    "Init/Data/List/Basic.ilean", "Lake/Build/Module.ir", "Init/Data/List/Basic.trace", "Init/Data/Nope", "Nope", "Init/Nope.olean"]
  for path in of do
    let path := lib / path
    let kind ← said do
      match (← path.metadata).type with
      | .dir => return "a folder"
      | .file => return "a file"
      | _ => return "something else"
    let real ← said do return (← IO.FS.realPath path).toString
    let files ← said do
      return toString (sorted <| (← path.readDir).map (·.fileName) |>.filter fun name => isModules name || !name.contains '.')
    IO.println (below s!"{path}: {← path.pathExists}, {← path.isDir}, {kind}, {real}\n  {files}")
  -- `findAllWithExt` is `walkDir` and a filter
  let data := lib / "Init" / "Data"
  for (dir, ext) in [(lib, "olean"), (lib, "ilean"), (lib, "ir"), (lib, "private"), (data, "olean"), (data, "ilean"), (lib / "Nope", "olean")] do
    let found := sorted ((← SearchPath.findAllWithExt [dir] ext).map (below ·.toString))
    let mut walked := #[]
    if ← dir.isDir then
      walked := (← dir.walkDir).filter (·.extension == some ext)
    IO.println s!"{below dir.toString}, .{ext}: {found.length}, {hash found}, as by walkDir: {found == sorted (walked.map (below ·.toString))}"
  for name in ["Init", "Init/Data/List/Basic", "Lean/Meta/Basic", "Lake/Build/Module"] do
    let ilean := lib / s!"{name}.ilean"
    let text ← IO.FS.readFile ilean
    IO.println s!"{name}.ilean: {(← ilean.metadata).byteSize} bytes, {text.utf8ByteSize} read, {hash text}"
