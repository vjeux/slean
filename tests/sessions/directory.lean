-- spec 040 FR133: a file that changes the directory that the process is in. What it changes is its own: whoever runs beside it in one process
-- and after it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  IO.Process.setCurrentDir "/"
  if (← IO.Process.getCurrentDir) == "/" then Lean.logInfo "changed"
