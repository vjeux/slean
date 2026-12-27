-- spec 040 FR133: a file that changes where the standard streams go, of its thread and of those that its tasks run on, which keep it for whoever
-- comes next. What it changes is its own: whoever runs beside it in one process and after it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  let nowhere : IO.FS.Stream := {
    flush := pure (), read := fun _ => pure .empty, write := fun _ => pure ()
    getLine := pure "a line", putStr := fun _ => pure (), isTty := pure false }
  let change : IO Unit := do
    let _ ← IO.setStdout nowhere
    let _ ← IO.setStderr nowhere
    let _ ← IO.setStdin nowhere
  let tasks ← (Array.range 32).mapM fun _ => IO.asTask do change; IO.sleep 50
  change
  for t in tasks do let _ ← IO.wait t
  Lean.logInfo "changed"
