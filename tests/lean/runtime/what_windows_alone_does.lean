-- on: windows (its files, its links and its variables)
import Lean
import Std.Internal.UV.System

/-! What Lean's runtime does on Windows alone, or has the system or libuv do there (spec 035 FR11): a variable that a program
sets is one of the system's, and `IO.getEnv` asks the C library, which has its own from when the program began; what can be opened
and has no path keeps its name; the console is no file, and nobody waits for its input; a directory is of no bytes; a file that's
appended to can be locked and cut; another name of a read-only file stays so when the one is removed; a link that was made for a
directory can be listed, wherever it leads; and of a library or a module's file that can't be opened it says the system's number. -/

open Std.Internal.UV.System

#eval do
  osSetenv "SLEAN_TESTS_OWN" "1"
  IO.println s!"{← osGetenv "SLEAN_TESTS_OWN"} {← IO.getEnv "SLEAN_TESTS_OWN"} {← osGetenv "slean_tests_own"}"
#eval do
  osUnsetenv "SystemRoot"
  IO.println s!"{(← osGetenv "SystemRoot").isSome} {(← IO.getEnv "SYSTEMROOT").isSome} {(← IO.getEnv "SystemRoot").isSome}"
  osSetenv "SystemRoot" ((← IO.getEnv "SystemRoot").getD "")
#eval show IO Unit from do IO.println s!"{← IO.getEnv "=C:"} {← IO.getEnv ""} {← IO.getEnv "="}"

/-- `f`'s answer, or its error, with `dir` called DIR. -/
def tell (dir : System.FilePath) (n : String) (f : IO String) : IO Unit := do
  let said ← try f catch e => pure s!"throws {e}"
  IO.println s!"{n}: {said.replace dir.toString "DIR"}"

#eval tell "NUL " "realPath NUL" (return (← IO.FS.realPath "NUL").toString)
#eval tell "NUL " "realPath nul:" (return (← IO.FS.realPath "nul:").toString)
#eval do
  for n in ["CONIN$", "CONOUT$", "NUL"] do
    tell "NUL " s!"metadata {n}" (return s!"{repr (← System.FilePath.metadata n).type}")
    tell "NUL " s!"pathExists {n}" (return s!"{← System.FilePath.pathExists n}")
    tell "NUL " s!"readBinFile {n}" (return s!"{(← IO.FS.readBinFile n).size}")

/-- A line for `cmd`, in the way of Lean's own tests (lean4#8547): the name ends at the quotation mark. -/
def cmd (line : String) : IO Unit := do
  let o ← IO.Process.output { cmd := s!"cmd\" /c \"{line}" }
  if o.exitCode != 0 then IO.println s!"{o.exitCode}: {o.stderr}"

#eval show IO Unit from IO.FS.withTempDir fun d => do
  let tell := tell d
  let (a, b) := (d / "a.txt", d / "b.txt")
  IO.FS.writeFile a "hello world\n"
  tell "one that's appended to, cut" do
    let h ← IO.FS.Handle.mk a .append
    h.putStr "more"; h.flush; h.truncate; h.putStr "x"; h.flush
    return (repr (← IO.FS.readFile a)).pretty
  tell "and locked" do
    let h ← IO.FS.Handle.mk a .append
    h.lock; let again ← h.tryLock; h.unlock; h.unlock
    return s!"{again}"
  tell "one that's read, cut" do
    let h ← IO.FS.Handle.mk a .read
    let line ← h.getLine; h.truncate
    return (repr line).pretty
  cmd s!"attrib +r {a}"
  tell "a read-only one, written" do IO.FS.writeFile a "z"; IO.FS.readFile a
  IO.FS.hardLink a b
  tell "and removed" do IO.FS.removeFile a; return s!"{← a.pathExists}"
  tell "its other name, written" do IO.FS.writeFile b "z"; IO.FS.readFile b
  IO.setAccessRights b { user := { read := true, write := true } }
  tell "and after chmod" do IO.FS.writeFile b "z"; IO.FS.readFile b
  IO.setAccessRights b { user := { read := true } }
  tell "and after another" do IO.FS.writeFile b "y"; IO.FS.readFile b
  IO.FS.removeFile b

#eval show IO Unit from IO.FS.withTempDir fun d => do
  let tell := tell d
  let to := d / "to"
  IO.FS.createDir to
  IO.FS.writeFile (to / "x") ""
  cmd s!"mklink /d {d / "link"} {to} > NUL"
  cmd s!"mklink /d {d / "nowhere"} {d / "nothing"} > NUL"
  cmd s!"mklink /j {d / "junction"} {to} > NUL"
  cmd s!"mklink {d / "file"} {to / "x"} > NUL"
  for n in ["link", "nowhere", "junction", "file", "nothing", "to\\x", "to"] do
    tell s!"readDir {n}" (return s!"{(← (d / n).readDir).map (·.fileName)}")
    tell s!"metadata {n}" (return s!"{repr (← (d / n).metadata).type} {(← (d / n).metadata).byteSize}")
    tell s!"pathExists {n}" (return s!"{← (d / n).pathExists} {← (d / n).isDir}")
    tell s!"realPath {n}" (return s!"{((← IO.FS.realPath (d / n)).toString.splitOn "\\").getLast?}")
  for n in ["link", "nowhere", "junction", "file"] do
    tell s!"removeFile {n}" do IO.FS.removeFile (d / n); return s!"{(← d.readDir).size}"
  tell "what the links led to" (return s!"{(← to.readDir).map (·.fileName)}")

#eval show IO Unit from do
  let (_, file) ← IO.FS.createTempFile
  let dir ← IO.FS.createTempDir
  let shape (p : System.FilePath) : String := let n := p.fileName.getD ""; s!"{n.length} {n.take 6}"
  IO.println s!"{shape file}, {shape dir}"
  IO.FS.removeDir dir

#eval show IO Unit from IO.FS.withTempDir fun d => do
  let tell := tell d
  let load (n : String) := tell s!"load {n}" do let _ ← Lean.Dynlib.load (d / n); return "loaded"
  let read (n : String) := tell s!"read {n}" do let _ ← Lean.readModuleData (d / n); return "read"
  let save (n : String) := tell s!"save {n}" do
    let none : Lean.ModuleData :=
      { isModule := false, imports := #[], constNames := #[], constants := #[], extraConstNames := #[], entries := #[] }
    Lean.saveModuleData (d / n) `A none
    return "saved"
  for n in ["text.dll", "text.olean"] do IO.FS.writeFile (d / n) "text"
  IO.FS.createDir (d / "dir")
  load "none.dll"; load "text.dll"; load "dir"
  read "none.olean"; read "text.olean"; read "dir"
  save "dir"; save "no\\a.olean"; save "a.olean"; save "a.olean"
  let h ← IO.FS.Handle.mk (d / "text.olean") .readWrite
  read "text.olean"
  save "text.olean"
  h.flush
