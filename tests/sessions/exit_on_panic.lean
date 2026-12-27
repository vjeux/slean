-- spec 040 FR133: a file that changes that a panic ends the process. What it changes is its own: whoever runs beside it in one process and
-- after it finds nothing of it.
-- ends: 0 changed
module
import all Lean.Shell
import Lean
run_cmd
  Lean.Internal.setExitOnPanic true
  Lean.logInfo "changed"
