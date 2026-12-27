-- spec 040 FR133: a file that changes which linters look at each command. What it changes is its own: whoever runs beside it in one process
-- and after it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  Lean.Elab.Command.lintersRef.modify (·.push { run := fun _ => Lean.logInfo "changed" })
#eval 1
