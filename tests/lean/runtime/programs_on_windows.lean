-- on: windows (where it looks for a program, and what a child is given)

/-! `IO.Process.spawn` on Windows (spec 035 FR11). Windows itself looks for the program there, as for Lean's runtime: beside this
program, in this process's directory, in the system's, and along this process's `PATH`, whatever the child is given. Two variables
whose names differ in capitals alone are two. (How an argument reaches the program is a listed difference, so no program has one
here, and `cmd` gets its line by the way of Lean's own tests, lean4#8547.) -/

/-- `f`'s answer, or its error, with `dir` called DIR. -/
def tell (dir : System.FilePath) (n : String) (f : IO String) : IO Unit := do
  let said ← try f catch e => pure s!"throws {e}"
  IO.println s!"{n}: {said.replace dir.toString "DIR"}"

#eval show IO Unit from IO.FS.withTempDir fun d => do
  let tell := tell d
  let root : System.FilePath := (← IO.getEnv "SystemRoot").getD "C:\\Windows"
  let before ← IO.Process.getCurrentDir
  let hostname := root / "System32" / "hostname.exe"
  let (a, b) := (d / "a", d / "b")
  for dir in [a, b] do IO.FS.createDir dir
  for to in [a / "who.exe", b / "whob.exe", b / "who.with.dots", b / "nodots"] do
    IO.FS.writeBinFile to (← IO.FS.readBinFile hostname)
  let host ← IO.Process.run { cmd := "hostname" }
  let run (n : String) (args : IO.Process.SpawnArgs) := tell n do
    let o ← IO.Process.output args
    return s!"{o.exitCode} {if o.stdout == host then "HOST" else (repr o.stdout).pretty} {o.stderr}"
  -- where it's looked for
  let path := (← IO.getEnv "PATH").getD ""
  run "by the child's PATH" { cmd := "who", env := #[("PATH", some a.toString)] }
  run "by the child's PATH, with this one's" { cmd := "who", env := #[("PATH", some s!"{b};{a};{path}")] }
  run "in the child's directory" { cmd := "who", cwd := a }
  run "in the child's directory, by a path" { cmd := ".\\who", cwd := a }
  run "by its path, with no extension" { cmd := (a / "who").toString }
  run "by its path" { cmd := (a / "who.exe").toString }
  run "by its path, with slashes" { cmd := (a / "who.exe").toString.map fun c => if c == '\\' then '/' else c }
  run "with dots" { cmd := (b / "who.with.dots").toString }
  run "without a dot" { cmd := (b / "nodots").toString }
  IO.Process.setCurrentDir a
  run "in this directory" { cmd := "who" }
  run "in this directory, by a path" { cmd := ".\\who" }
  run "from this directory" { cmd := "..\\b\\whob" }
  run "in this directory, with another for the child" { cmd := "who", cwd := b }
  IO.Process.setCurrentDir before
  -- what is none
  for no in [a.toString, "/", a.toString ++ "\\", "", " ", ".", "no such program"] do
    run s!"no program: {repr (no.replace d.toString "DIR")}" { cmd := no }
  IO.FS.writeFile (a / "text.exe") "text"
  run "a text" { cmd := (a / "text.exe").toString }
  run "no such directory" { cmd := "hostname", cwd := d / "none" }
  run "one that ends with its name" { cmd := "hostname\x00.exe", args := #["-s"] }
  -- what the child has
  IO.FS.writeFile (a / "b.bat") "@echo off\r\necho hello\r\nexit /b 3\r\n"
  run "a batch file" { cmd := (a / "b.bat").toString }
  let set (n : String) (env : Array (String × Option String)) (inheritEnv := true) :=
    run n { cmd := "cmd\" /c \"set SLEAN_T", env, inheritEnv }
  set "no variable" #[]
  set "variables" #[("SLEAN_T", some "a"), ("Slean_t", some "b"), ("SLEAN_T2", none), ("SLEAN_T", some "c"), ("SLEAN_T3", some "")]
  set "variables alone" #[("SLEAN_T", some "a")] (inheritEnv := false)
  run "a session of its own" { cmd := "hostname", setsid := true }

/-! A child reads what it's given, and writes more than a pipe holds, on both of its streams. -/
#eval show IO Unit from do
  let child ← IO.Process.spawn { cmd := "findstr\" \"line", stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let writes ← IO.asTask do for n in [0:5000] do stdin.putStr s!"line {n}\r\n"
  let read ← child.stdout.readToEnd
  IO.println s!"{read.length} {← child.wait} {writes.get.isOk}"
#eval show IO Unit from do
  let o ← IO.Process.output { cmd := "cmd\" /c \"for /L %i in (1,1,2000) do @(echo out %i & echo error %i>&2)" }
  IO.println s!"{o.exitCode} {o.stdout.length} {o.stderr.length}"
