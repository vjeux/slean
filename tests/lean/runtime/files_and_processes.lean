import Lean
/-!
What Lean's functions of input and output say of files, directories, processes and texts: each on what exists, on what doesn't, and on
what is something else than it should be (spec 001 FR1).
-/
open Lean System
def said {α} [ToString α] (what : String) (x : IO α) : IO Unit := do
  match ← x.toBaseIO with
  | .ok a => IO.println s!"{what}: {a}"
  | .error e => IO.println s!"{what} throws: {e}"
def did (what : String) (x : IO Unit) : IO Unit := said what (do x; return "done")
#eval show IO Unit from do
  let d : FilePath := "io-scratch"
  if ← d.pathExists then IO.FS.removeDirAll d
  did "createDirAll" (IO.FS.createDirAll (d / "a" / "b" / "c"))
  did "createDirAll again" (IO.FS.createDirAll (d / "a" / "b" / "c"))
  did "createDirAll with a dot" (IO.FS.createDirAll (d / "." / "a" / ".." / "x" / "y"))
  did "createDirAll of nothing" (IO.FS.createDirAll "")
  did "createDir again" (IO.FS.createDir d)
  did "createDir below nothing" (IO.FS.createDir (d / "no" / "such"))
  did "writeFile" (IO.FS.writeFile (d / "a" / "f.txt") "é\n€\r\n😀\n\nlast")
  did "writeFile empty" (IO.FS.writeFile (d / "a" / "empty") "")
  did "writeFile with a zero" (IO.FS.writeFile (d / "a" / "zero") "a\x00b\n")
  did "writeFile to a directory" (IO.FS.writeFile (d / "a") "x")
  did "writeFile below nothing" (IO.FS.writeFile (d / "no" / "such") "x")
  did "writeFile below a file" (IO.FS.writeFile (d / "a" / "f.txt" / "x") "x")
  did "createDirAll below a file" (IO.FS.createDirAll (d / "a" / "f.txt" / "x"))
  did "createDirAll of a file" (IO.FS.createDirAll (d / "a" / "f.txt"))
  did "writeBinFile" (IO.FS.writeBinFile (d / "a" / "bin") ⟨#[0xff, 0xfe, 0x41, 0x0a, 0x80]⟩)
  for f in ["f.txt", "empty", "zero", "bin", "none", "b"] do
    said s!"readFile {f}" (do return (← IO.FS.readFile (d / "a" / f)).quote)
    said s!"readBinFile {f}" (do return (← IO.FS.readBinFile (d / "a" / f)))
    said s!"lines {f}" (do return (← IO.FS.lines (d / "a" / f)).map String.quote)
    said s!"pathExists {f}" (d / "a" / f : FilePath).pathExists
    said s!"isDir {f}" (d / "a" / f : FilePath).isDir
    said s!"metadata {f}" (do let m ← (d / "a" / f : FilePath).metadata; return s!"{m.byteSize} {repr m.type}")
    said s!"realPath {f}" (do return (toString (← IO.FS.realPath (d / "a" / f))).splitOn "io-scratch" |>.getLast!)
  for p in ["", ".", "/", "io-scratch/", "io-scratch//a///f.txt", "io-scratch/a/f.txt/", "io-scratch/a/f.txt/.", "io-scratch/a\x00/f.txt", "io-scratch/a/../a/f.txt"] do
    said s!"pathExists {p.quote}" (p : FilePath).pathExists
    said s!"isDir {p.quote}" (p : FilePath).isDir
  let names (p : FilePath) : IO String := do
    let es ← p.readDir
    return toString ((es.map fun e => (e.fileName, e.root.toString, e.path.toString)).qsort fun a b => a.1 < b.1)
  for p in [d, d / "a", d / "a" / "b", d / "none", d / "a" / "f.txt", (d.toString ++ "/" : FilePath)] do said s!"readDir {p}" (names p)
  for p in [d, d / "none", d / "a" / "f.txt", (d.toString ++ "/" : FilePath)] do
    said s!"walkDir {p}" (do return (← p.walkDir).map toString |>.qsort (· < ·))
    said s!"walkDir {p}, not into b" (do return (← p.walkDir (fun q => return q.fileName != some "b")).map toString |>.qsort (· < ·))
  did "rename" (IO.FS.rename (d / "a" / "f.txt") (d / "g.txt"))
  did "rename what isn't there" (IO.FS.rename (d / "a" / "f.txt") (d / "h.txt"))
  did "rename onto a directory" (IO.FS.rename (d / "g.txt") (d / "a"))
  did "rename a directory onto a file" (IO.FS.rename (d / "a") (d / "g.txt"))
  did "removeFile" (IO.FS.removeFile (d / "g.txt"))
  did "removeFile again" (IO.FS.removeFile (d / "g.txt"))
  did "removeFile of a directory" (IO.FS.removeFile (d / "a"))
  did "removeDir that isn't empty" (IO.FS.removeDir (d / "a"))
  did "removeDirAll of a file" (IO.FS.removeDirAll (d / "a" / "empty"))
  did "removeDirAll of nothing" (IO.FS.removeDirAll (d / "none"))
  did "removeDirAll" (IO.FS.removeDirAll d)
  said "pathExists after" d.pathExists
#eval show IO Unit from do
  -- a file handle, line by line and by pieces
  let f : FilePath := "io-handle.txt"
  IO.FS.writeFile f "one\ntwo\r\nthrée\n\nend"
  let h ← IO.FS.Handle.mk f .read
  for _ in [0:7] do said "getLine" (do return (← h.getLine).quote)
  did "write to a reader" (h.putStr "x")
  let h ← IO.FS.Handle.mk f .read
  for n in [0, 1, 5, 6, 100, 3] do said s!"read {n}" (do return (← h.read n.toUSize))
  let h ← IO.FS.Handle.mk f .append
  did "append" (h.putStrLn "more")
  did "flush" h.flush
  said "read an appender" (do return (← h.getLine).quote)
  let h ← IO.FS.Handle.mk f .readWrite
  did "readWrite writes over" (h.putStr "ONE")
  did "rewind" h.rewind
  said "readToEnd" (do return (← h.readToEnd).quote)
  said "readToEnd again" (do return (← h.readToEnd).quote)
  did "truncate" h.truncate
  did "writeNew of what's there" (do discard <| IO.FS.Handle.mk f .writeNew)
  did "read of what isn't" (do discard <| IO.FS.Handle.mk "io-none" .read)
  let h ← IO.FS.Handle.mk f .write
  did "putStr" (h.putStr "é")
  h.flush
  said "after write" (do return (← IO.FS.readFile f).quote)
  IO.FS.withFile f .read fun h => said "withFile" (do return (← h.readToEnd).quote)
  let b ← IO.mkRef { : IO.FS.Stream.Buffer }
  let s := IO.FS.Stream.ofBuffer b
  s.putStr "a\nb"
  s.write ⟨#[0xc3, 0xa9, 0x0a]⟩
  b.modify fun b => { b with pos := 0 }
  for _ in [0:4] do said "a stream's line" (do return (← s.getLine).quote)
  IO.FS.removeFile f
  let (r, x) ← IO.FS.withIsolatedStreams (do IO.println "out"; IO.eprintln "err"; IO.print "é"; return 5) false
  IO.println s!"{r.quote} {x}"
  let (r, x) ← IO.FS.withIsolatedStreams (do IO.println "out"; IO.eprintln "err"; return 5) true
  IO.println s!"{r.quote} {x}"
#eval show IO Unit from do
  -- (a program that isn't there: the child's exit code; what it prints is what this one hadn't written yet)
  for (cmd, cwd) in [("no-such-program", none), ("/", none), ("", none), ("pwd", some "/no/such/directory")] do
    said s!"{cmd.quote} in {cwd.map toString}" (do return (← IO.Process.output { cmd, cwd := cwd.map FilePath.mk }).exitCode)
  let run (cmd : String) (args : Array String) (input? : Option String := none) (cwd : Option FilePath := none) (env : Array (String × Option String) := #[]) :=
    said s!"{cmd} {args}" (do let o ← IO.Process.output { cmd, args, cwd, env } input?; return s!"{o.exitCode} {o.stdout.quote} {o.stderr.quote}")
  run "echo" #["a b", "é"]
  run "sh" #["-c", "echo x; echo y 1>&2; exit 3"]
  run "sh" #["-c", "exit 256"]
  run "sh" #["-c", "kill -9 $$"]
  run "sh" #["-c", "kill -15 $$"]
  run "cat" #[] (some "given\nwithout an end")
  run "cat" #[] none
  run "head" #["-c", "1"] (some ("".pushn 'x' 200000))
  run "pwd" #[] none (some "/")
  run "sh" #["-c", "echo $A.$B.${HOME:+set}"] none none #[("A", some "1"), ("B", some ""), ("HOME", none)]
  run "sh" #["-c", "echo $A"] none none #[("A", some "1"), ("A", some "2")]
  run "printf" #["\\377\\376"]
  said "run" (do return (← IO.Process.run { cmd := "echo", args := #["a"] }).quote)
  said "run that fails" (do return (← IO.Process.run { cmd := "sh", args := #["-c", "echo o; echo e 1>&2; exit 2"] }).quote)
  said "spawn" (do
    let c ← IO.Process.spawn { cmd := "sh", args := #["-c", "read x; echo got $x; read y; echo then $y; exit 7"], stdin := .piped, stdout := .piped, stderr := .piped }
    let (h, c) ← c.takeStdin
    h.putStrLn "one"
    h.flush
    let l ← c.stdout.getLine
    h.putStrLn "two"
    h.flush
    let r ← c.stdout.readToEnd
    let w ← c.wait
    return s!"{l.quote} {r.quote} {w} {← c.wait}")
  said "tryWait and kill" (do
    let c ← IO.Process.spawn { cmd := "sh", args := #["-c", "echo there; exec sleep 100"], stdout := .piped, setsid := true }
    -- (a group is there once its first process has made it)
    discard c.stdout.getLine
    let a ← c.tryWait
    c.kill
    return s!"{a} {← c.wait}")
  said "output of what is piped" (do let o ← IO.Process.output { cmd := "cat", stdin := .null, stdout := .null, stderr := .inherit }; return s!"{o.exitCode} {o.stdout.quote}")
  said "getEnv" (do return (← IO.getEnv "NO_SUCH_VARIABLE"))
  said "getEnv of nothing" (do return (← IO.getEnv ""))
  said "getEnv with =" (do return (← IO.getEnv "A=B"))
