-- on: windows (which names a file can have)
/-! What the functions on files make of names that Windows reads in a way of its own (spec 035 FR11): a device in any directory (`NUL`, `aux.h`), dots and spaces
at the end, letters that no name has, and slashes of both kinds. -/

/-- `f`'s answer, or its error, with `dir` called DIR and a line's end `~`. -/
def said (dir : System.FilePath) (f : IO String) : IO String := do
  let s ← try f catch e => return clean s!"throws {e}"
  return clean s
where clean (s : String) := (s.replace dir.toString "DIR").replace "\n" "~"

def ask (dir p : System.FilePath) : IO Unit := do
  let kind := do
    let m ← p.metadata
    return match m.type with | .dir => "a directory" | .file => s!"{m.byteSize} bytes" | .symlink => "a link" | .other => "something else"
  IO.println s!"  there {← p.pathExists}, a directory {← p.isDir}: {← said dir kind}; read: {← said dir do return s!"{(← IO.FS.readBinFile p).size}"}"
  IO.println s!"  listed: {← said dir do return s!"{(← p.readDir).size}"}"

def names : List String :=
  ["NUL", "nul.txt", "x/NUL", "aux.h", "COM1", "con", "a.", "a ", "a..", ".a", "a?", "a*", "a|", "a<b", "a\"", "a\tb", "a/", "a\\", "x//y", "x/./y", "x/../y",
   "x\\\\y", "é", "漢字", "%TEMP%", "~", ".", ""]

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  for n in names do
    IO.FS.createDir (dir / "x")
    let p : System.FilePath := ⟨s!"{dir}/{n}"⟩
    IO.println s!"{n.quote}"
    ask dir p
    IO.println s!"  written: {← said dir do IO.FS.writeFile p "abc"; return "done"}"
    ask dir p
    IO.println s!"  in the directory: {(← dir.readDir).map (·.fileName) |>.qsort (· < ·)}"
    IO.println s!"  removed: {← said dir do IO.FS.removeFile p; return "done"}"
    IO.println s!"  made a directory: {← said dir do IO.FS.createDir p; return "done"}, removed: {← said dir do IO.FS.removeDir p; return "done"}"
    for e in ← dir.readDir do
      if ← e.path.isDir then IO.FS.removeDirAll e.path else IO.FS.removeFile e.path
