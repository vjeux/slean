/-!
spec 010 FR14, FR15: what a program printed before its process ends is written, however it ends, and in
output merged from both streams (`> file 2>&1`) it comes where Lean writes it. The C library
buffers a program's standard output when it goes to a file, so each way of ending decides: running
out of memory and an internal panic print their message first and the output at `exit`; a panic that
ends the process, and the error that ends `lean`, write the output out first.

slean lost the output of a program that ran out of memory, and of one that panicked under
`LEAN_ABORT_ON_PANIC`, and printed the others in another order.
-/

def prog : String := r#"
@[noinline] def huge (n : Nat) : Array Nat := Array.replicate (2 ^ n) 0
@[noinline] def bytes (n : Nat) : ByteArray := ByteArray.emptyWithCapacity (2 ^ n)
@[noinline] def shift (n : Nat) : Nat := 1 <<< (2 ^ n)
@[noinline] def idx (a : Array Nat) (i : Nat) : Nat := a[i]!

def main (args : List String) : IO UInt32 := do
  IO.println "out 1"
  IO.eprintln "err 1"
  match args.head? with
  | "array" => IO.println s!"{(huge 58).size}"        -- a block the system refuses
  | "overflow" => IO.println s!"{(huge 61).size}"     -- a size in bytes past 2^64
  | "size" => IO.println s!"{(huge 64).size}"         -- a number that is no size
  | "bytes" => IO.println s!"{(bytes 60).size}"
  | "shift" => IO.println s!"{(shift 50).log2}"
  | "panic" => IO.println s!"{idx #[1] 5}"
  | "exit" => IO.Process.exit 3
  | "throw" => throw <| .userError "thrown"
  | "return" => return 4
  | _ => pure ()
  IO.println "out 2"
  return 0
"#

/-- The command's output in the directory `dir`, both streams into one file, and its exit code. -/
def merged (dir : System.FilePath) (cmd : String) (env : Array (String × Option String)) : IO Unit := do
  let r ← IO.Process.output {
    cmd := "sh"
    args := #["-c", s!"{cmd} > process_end_out.txt 2>&1"]
    cwd := dir
    env := env ++ #[("LEAN_BACKTRACE", some "0")]
  }
  let out ← IO.FS.readFile (dir / "process_end_out.txt")
  IO.println s!"exit code {r.exitCode}: {out.replace "\n" " | "}"

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "process_end_prog.lean") (prog.replace "args.head?" "args.headD \"\"")
  IO.FS.writeFile (dir / "process_end_file.lean") "#eval 1\n#eval IO.println \"two\"\n"
  let lean ← IO.appPath
  let some bin := lean.parent | throw <| .userError "no toolchain bin directory"
  let compile ← IO.Process.output {
    cmd := lean.toString
    args := #["-c", "process_end_prog.c", "process_end_prog.lean"]
    cwd := dir
  }
  let link ← IO.Process.output {
    cmd := (bin / "leanc").toString
    args := #["-O3", "-DNDEBUG", "-o", "process_end_prog", "process_end_prog.c"]
    cwd := dir
  }
  IO.println s!"lean -c: {compile.exitCode}, leanc: {link.exitCode}"
  for how in ["array", "overflow", "size", "bytes", "shift", "panic", "exit", "throw", "return", ""] do
    IO.println s!"{how}:"
    for env in [#[], #[("LEAN_ABORT_ON_PANIC", some "1")]] do
      merged dir s!"./process_end_prog {how}" env
      merged dir s!"'{lean}' --run process_end_prog.lean {how}" env
  -- the error that ends `lean`
  for args in ["-o none/x.olean", "-i none/x.ilean", "--run"] do
    IO.println s!"lean {args}:"
    merged dir s!"'{lean}' {args} process_end_file.lean" #[]
