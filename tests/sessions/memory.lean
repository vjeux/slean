-- spec 040 FR133: a file that lowers how much memory its process may have, below what it has. What it changes is its own: whoever runs beside it
-- in one process and after it finds nothing of it.
-- ends: 0 changed
module
import all Lean.Shell
import Lean
run_cmd
  Lean.logInfo "changed"
  Lean.Internal.setMaxMemory (USize.ofNat (1024 * 1024))
