/-! Child processes on the runtime: `IO.Process.output`, exit codes (including a signal), piped
stdin, environment and working directory settings, `kill`, `tryWait`, `takeStdin`, and a command
and a working directory that do not exist, which are an error since Lean 4.37 and were an exit code before. -/

def fmt (o : IO.Process.Output) : String :=
  s!"exit {o.exitCode} stdout {repr o.stdout} stderr {repr o.stderr}"

def catThrough (input : String) : IO String := do
  let child ← IO.Process.spawn { cmd := "cat", stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  -- `stdin` is not used below: its last reference is dropped here, which closes the pipe
  let out ← child.stdout.readToEnd
  let code ← child.wait
  return s!"{repr out} exit {code}"

def main : IO Unit := do
  IO.println (fmt (← IO.Process.output { cmd := "echo", args := #["hello", "world"] }))
  IO.println (fmt (← IO.Process.output { cmd := "sh", args := #["-c", "echo out; echo err >&2; exit 3"] }))
  IO.println (fmt (← IO.Process.output { cmd := "sh", args := #["-c", "kill -9 $$"] }))
  -- environment: set, set then unset, and no inheritance
  IO.println (fmt (← IO.Process.output {
    cmd := "sh", args := #["-c", "echo \"[$SLEAN_A][$SLEAN_B]\""],
    env := #[("SLEAN_A", some "a"), ("SLEAN_B", some "b"), ("SLEAN_B", none)] }))
  IO.println (fmt (← IO.Process.output {
    cmd := "/usr/bin/env", inheritEnv := false, env := #[("ONLY", some "1")] }))
  -- working directory
  IO.println (fmt (← IO.Process.output { cmd := "pwd", cwd := some "/" }))
  -- piped stdin
  IO.println (← catThrough "through a pipe\nand a second line\n")
  -- kill, tryWait
  let child ← IO.Process.spawn { cmd := "sleep", args := #["30"] }
  IO.println s!"running: {(← child.tryWait).isNone}"
  child.kill
  IO.println s!"killed: exit {← child.wait}"
  -- a new session, killed as a process group
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", "echo ready; exec sleep 30"], stdout := .piped, setsid := true }
  -- the child has called `setsid` once it runs the command
  IO.println s!"group: {repr (← child.stdout.getLine)}"
  child.kill
  IO.println s!"killed group: exit {← child.wait}"
  -- a command that does not exist
  try
    IO.println (fmt (← IO.Process.output { cmd := "slean-no-such-command" }))
  catch e =>
    IO.println s!"no such command: {e}"
  -- a working directory that does not exist
  try
    IO.println (fmt (← IO.Process.output { cmd := "pwd", cwd := some "/slean-no-such-dir" }))
  catch e =>
    IO.println s!"no such directory: {e}"
  -- `run` fails on a nonzero exit code
  try
    discard <| IO.Process.run { cmd := "false" }
  catch e =>
    IO.println s!"run: {e}"
