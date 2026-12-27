-- spec 040 FR133: a file that changes which attributes there are. What it changes is its own: whoever runs beside it in one process and after
-- it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  Lean.attributeMapRef.modify (·.erase `simp)
  Lean.logInfo "changed"
