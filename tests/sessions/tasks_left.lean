-- spec 040 FR133: a file that ends while its tasks run on and print something every now and then. What it does is its own: whoever runs beside it
-- in one process and after it finds nothing of it.
-- ends: 0 changed
import Lean
run_cmd
  for i in [0:8] do
    let _ ← IO.asTask (prio := if i % 2 = 0 then .default else .dedicated) do
      for _ in [0:600] do IO.sleep 100; IO.println "a task that was left"; IO.eprintln "a task that was left"
  Lean.logInfo "changed"
