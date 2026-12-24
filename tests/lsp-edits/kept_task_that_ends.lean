-- lsp-edits: module KeptTask
import Lean
open Lean Elab Command

/-- A task that ends by itself, which a command leaves for others. -/
initialize kept : EnvExtension (Option (Task Unit)) ← registerEnvExtension (pure none)
elab "keep_task" : command => do
  let task ← BaseIO.asTask (prio := .dedicated) (IO.sleep 2500)
  modifyEnv (kept.setState · (some task))
elab "ask_task" : command => do
  let some task := kept.getState (← getEnv) | throwError "nobody kept one"
  logInfo m!"ended: {← IO.hasFinished task}"
-- lsp-edits: first version
import KeptTask
-- spec 043 FR28: the task is asked for right after it has begun, and has ended when the next version comes, in which stock
-- Lean begins a new one.
-- lsp-edits: after the same edits
theorem above : 1 + 1 = 2 := by rfl
keep_task
ask_task
run_cmd IO.sleep 2700
-- lsp-edits: next version
import KeptTask
-- spec 043 FR28: the task is asked for right after it has begun, and has ended when the next version comes, in which stock
-- Lean begins a new one.
-- lsp-edits: after the same edits
theorem above : 1 + 1 = 2 := by exact rfl
keep_task
ask_task
run_cmd IO.sleep 2700
