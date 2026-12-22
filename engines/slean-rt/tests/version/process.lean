/-! Child processes and environment variables: what a program sees of them differs between Lean
versions. The expected output is stock Lean's. -/
def try' (what : String) (x : IO String) : IO Unit := do
  try IO.println s!"{what}: {← x}" catch e => IO.println s!"{what}: error: {(toString e).replace "\x00" "\\0"}"
def out (cmd : String) (args : Array String) (f : IO.Process.SpawnArgs → IO.Process.SpawnArgs := id) : IO String := do
  let r ← IO.Process.output (f { cmd, args })
  return s!"{r.exitCode} {repr r.stdout} {repr r.stderr}"
def main : IO Unit := do
  try' "missing command" (out "no-such-command-xyz" #[])
  try' "missing path" (out "/no/such/file" #["a"])
  try' "not executable" (out "/etc/passwd" #[])
  try' "missing dir" (out "true" #[] ({ · with cwd := some "/no/such/dir" }))
  try' "dir is a file" (out "true" #[] ({ · with cwd := some "/etc/passwd" }))
  try' "nul in arg" (out "echo" #["a\x00b"])
  try' "env" (out "sh" #["-c", "echo $A-$B-${HOME-none}"] ({ · with env := #[("A", some "1"), ("B=x", some "2"), ("", some "3"), ("HOME", none)] }))
  try' "exit code" (out "sh" #["-c", "echo e >&2; exit 7"])
  try' "signal" (out "sh" #["-c", "kill -9 $$"])
  try' "SIGPIPE" (out "sh" #["-c", "kill -PIPE $$; echo alive"])
  let c ← IO.Process.spawn { cmd := "sleep", args := #["30"], stdin := .piped }
  try' "tryWait running" (do return s!"{repr (← c.tryWait)}")
  let (_, c) ← c.takeStdin
  c.kill (force := false)
  try' "wait after term" (do return s!"{← c.wait}")
  try' "wait again" (do return s!"{← c.wait}")
  try' "tryWait after" (do return s!"{repr (← c.tryWait)}")
  try' "kill after" (do c.kill; return "ok")
  let g ← IO.Process.spawn { cmd := "sh", args := #["-c", "sleep 30"], setsid := true }
  IO.sleep 100
  g.kill
  try' "group" (do return s!"{← g.wait}")
  for n in ["PV=x", "", "PV"] do IO.println s!"getEnv {repr n}: {repr (← IO.getEnv n)}"
  let pid := (← IO.Process.spawn { cmd := "true", args := #[] }).pid
  IO.sleep 300
  IO.println s!"zombie left: {← System.FilePath.pathExists s!"/proc/{pid}"}"
