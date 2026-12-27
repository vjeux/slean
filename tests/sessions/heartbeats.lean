-- spec 040 FR133: a file that lowers how much work the kernel does before it gives up, on the thread that runs it and on those that its tasks
-- run on, which keep it for whoever comes next. What it changes is its own: whoever runs beside it in one process and after it finds nothing of it.
-- ends: 0 changed
module
import all Lean.Shell
import Lean
run_cmd
  let tasks ← (Array.range 32).mapM fun _ => IO.asTask do Lean.Internal.setMaxHeartbeat 1; IO.sleep 50
  Lean.Internal.setMaxHeartbeat 1
  for t in tasks do let _ ← IO.wait t
  Lean.logInfo "changed"
