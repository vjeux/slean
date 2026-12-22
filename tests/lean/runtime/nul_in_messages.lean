/-!
spec 010 FR72: Lean's runtime prints some texts through a C string, so that they end at their first NUL: the error of
a program that ends with an uncaught exception, the messages of `timeit` and `allocprof`, and the text of
`dbgTraceIfShared`. What a program prints itself keeps its NULs. The programs run in children, compiled and
interpreted; the times `timeit` prints are cut off.
-/

def prog : String := r#"
def main (args : List String) : IO UInt32 := do
  match args.headD "" with
  | "user" => throw <| IO.userError "a\x00b"
  | "file" => discard <| IO.FS.readFile "a\x00b"
  | "made" => throw <| IO.Error.noFileOrDirectory "a\x00b" 2 "c\x00d"
  | "timeit" => IO.println (repr (← timeit "a\x00b" (pure 5)))
  | "allocprof" => IO.println (repr (← allocprof "a\x00b" (pure 5)))
  | "shared" =>
    let x := args.map (·.length)
    IO.println s!"{dbgTraceIfShared "a\x00b" x} {x}"
  | _ => IO.println "a\x00b"; IO.eprintln "a\x00b"
  return 0
"#

#eval show IO Unit from do
  IO.FS.writeFile "nul_in_messages_prog.lean" prog
  let lean ← IO.appPath
  let some bin := lean.parent | throw <| .userError "no toolchain bin directory"
  let env := #[("LEAN_BACKTRACE", some "0")]
  discard <| IO.Process.run {
    cmd := lean.toString, args := #["-c", "nul_in_messages_prog.c", "nul_in_messages_prog.lean"], env }
  discard <| IO.Process.run {
    cmd := (bin / "leanc").toString, args := #["-o", "nul_in_messages_prog", "nul_in_messages_prog.c"], env }
  let show' (o : String) := ((o.splitOn "ms").headD "").quote
  for how in ["user", "file", "made", "timeit", "allocprof", "shared", "print"] do
    for (cmd, args) in [("./nul_in_messages_prog", #[how]),
        (lean.toString, #["--run", "nul_in_messages_prog.lean", how])] do
      let out ← IO.Process.output { cmd, args, env }
      let err := if how == "timeit" then (out.stderr.take 2).toString else out.stderr
      IO.println s!"{how}: {out.exitCode} {show' out.stdout} {show' err}"
