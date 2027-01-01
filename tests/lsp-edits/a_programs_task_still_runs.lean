-- lsp-edits: module Tasks
-- spec 043 FR19: a program's task still runs when the next command asks whether it has ended, and the command that made it runs again below an edit: nobody waits for that task there, as in official Lean.
import Lean
open Lean Elab Command
initialize kept : EnvExtension (Array (Task Nat)) ← registerEnvExtension (pure #[])
elab "keeps_tasks" : command => do
  let t ← BaseIO.asTask (prio := .dedicated) (do IO.sleep 700; return 1)
  let u ← BaseIO.mapTask (fun n => return n + 1) t
  let v ← BaseIO.bindTask t fun n => BaseIO.asTask (return n + 2)
  modifyEnv (kept.setState · #[t, u, v, t.map (· + 3), t.bind fun n => .spawn fun _ => n + 4])
-- (made by functions of Lean's that slean has in Rust)
initialize kept' : EnvExtension (Array (Task (Except IO.Error Nat))) ← registerEnvExtension (pure #[])
elab "keeps_others" : command => do
  let t ← IO.asTask (prio := .dedicated) (do IO.sleep 700; return 1)
  let u ← IO.mapTask (fun _ => return 2) t
  let v ← IO.bindTask t fun _ => IO.asTask (return 3)
  let w ← EIO.asTask (prio := .dedicated) (do IO.sleep 700; return 1)
  modifyEnv (kept'.setState · #[t, u, v, w])
elab "asks_others" : command => do
  let all := kept'.getState (← getEnv)
  logInfo m!"others ended {← all.mapM fun t => (IO.hasFinished t : BaseIO Bool)}"
elab "asks" : command => do
  let all := kept.getState (← getEnv)
  logInfo m!"ended {← all.mapM fun t => (IO.hasFinished t : BaseIO Bool)}"
elab "takes" : command => do
  let all := kept.getState (← getEnv)
  logInfo m!"{all.map (·.get)}"
-- lsp-edits: first version
import Tasks
theorem edited : 1 = 1 := by rfl
theorem between : 1 = 1 := by rfl
keeps_tasks
keeps_others
theorem between2 : 1 = 1 := by rfl
asks
asks_others
theorem between3 : 1 = 1 := by rfl
takes
asks
theorem last : 1 = 1 := by rfl
-- lsp-edits: next version
import Tasks
theorem edited : 1 = 1 := by decide
theorem between : 1 = 1 := by rfl
keeps_tasks
keeps_others
theorem between2 : 1 = 1 := by rfl
asks
asks_others
theorem between3 : 1 = 1 := by rfl
takes
asks
theorem last : 1 = 1 := by rfl
-- lsp-edits: next version
import Tasks
theorem edited : 1 = 1 := by exact rfl
theorem between : 1 = 1 := by rfl
keeps_tasks
keeps_others
theorem between2 : 1 = 1 := by rfl
asks
asks_others
theorem between3 : 1 = 1 := by rfl
takes
asks
theorem last : 1 = 1 := by rfl
-- lsp-edits: next version
import Tasks
theorem edited : 1 = 1 := by skip; rfl
theorem between : 1 = 1 := by rfl
keeps_tasks
keeps_others
theorem between2 : 1 = 1 := by rfl
asks
asks_others
theorem between3 : 1 = 1 := by rfl
takes
asks
theorem last : 1 = 1 := by rfl
