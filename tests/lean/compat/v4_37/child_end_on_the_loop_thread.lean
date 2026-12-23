import Std.Internal.UV.Timer
/-!
Spec 036 FR3: since Lean v4.37.0 the event loop's thread notes a child's end, between two callbacks.
So code that runs in a callback never sees the end of a child it started or killed itself, however
long it waits: `tryWait` gives `none`, and `wait` and `output` throw. Every other thread sees it, and
so does a later callback.
-/
open IO.Process

/-- Runs `act` on the event loop's thread, as what follows a timer there. -/
def onLoopThread (act : IO String) : IO Unit := do
  let caller ← IO.getTID
  for _ in [0:100] do
    let timer ← Std.Internal.UV.Timer.mk 10 false
    let task ← IO.mapTask (sync := true) (t := (← timer.next).result!) fun _ => do
      -- (this thread's, when the timer has fired already)
      if (← IO.getTID) == caller then return none
      return some (← act.toBaseIO)
    match ← IO.ofExcept (← IO.wait task) with
    | some (.ok s) => IO.println s; return
    | some (.error e) => IO.println s!"error: {e}"; return
    | none => pure ()
  throw <| IO.userError "the timer always fired before what follows it was added"

def nothing : StdioConfig := { stdin := .null, stdout := .null, stderr := .null }

def three : IO (Child nothing) :=
  spawn { cmd := "sh", args := #["-c", "exit 3"], toStdioConfig := nothing }

#eval onLoopThread do
  let child ← three
  IO.sleep 300
  return s!"tryWait of its own child: {← child.tryWait}"

#eval onLoopThread do
  let child ← three
  IO.sleep 300
  return s!"wait for its own child: {← child.wait}"

#eval onLoopThread do
  let out ← output { cmd := "sh", args := #["-c", "echo a; exec 1>&- 2>&-; exit 3"] }
  return s!"output of its own child: {out.exitCode} {out.stdout}"

#eval do
  let child ← spawn { cmd := "cat", stdin := .piped, stdout := .null, stderr := .null }
  onLoopThread do
    child.kill
    IO.sleep 300
    return s!"tryWait of a child it killed: {← child.tryWait}"
  IO.println s!"wait on another thread: {← child.wait}"
  onLoopThread do return s!"tryWait in a later callback: {← child.tryWait}"
  onLoopThread do return s!"wait in a later callback: {← child.wait}"
