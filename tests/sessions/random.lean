-- spec 040 FR133: a file that changes what the next random numbers are. What it changes is its own: whoever runs beside it in one process and
-- after it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  IO.setRandSeed 7
  let first ← IO.rand 0 1000000
  IO.setRandSeed 7
  if first == (← IO.rand 0 1000000) then Lean.logInfo "changed"
  IO.setRandSeed 7
