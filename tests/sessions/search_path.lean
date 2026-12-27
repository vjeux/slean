-- spec 040 FR133: a file that changes where modules are looked for. What it changes is its own: whoever runs beside it in one process and
-- after it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  Lean.searchPathRef.set []
  if (← Lean.searchPathRef.get).isEmpty then Lean.logInfo "changed"
