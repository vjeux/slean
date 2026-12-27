-- spec 040 FR133: a file that changes nothing, and ends its process. Whoever runs beside it in one process and after it is left alone.
-- ends: 3
import Lean
run_cmd (do let _ : Unit ← IO.Process.exit 3 : IO Unit)
