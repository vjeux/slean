-- spec 040 FR133: a file that changes how large a stack each thread gets that starts from now on. What it changes is its own: whoever runs
-- beside it in one process and after it finds nothing of it.
-- ends: 0 changed
module
import all Lean.Shell
import Lean
run_cmd
  Lean.Internal.setThreadStackSize (USize.ofNat (1024 * 1024))
  Lean.logInfo "changed"
