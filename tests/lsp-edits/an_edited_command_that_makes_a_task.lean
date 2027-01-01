-- lsp-edits: module MakesTasks
-- spec 043 FR19: the edited command itself makes a task that runs on, and the next command asks whether it has ended.
import Lean
open Lean Elab Command
initialize kept : EnvExtension (Array (Task Nat)) ← registerEnvExtension (pure #[])
elab "keeps_a_task " n:num : command => do
  let t ← BaseIO.asTask (prio := .dedicated) (do IO.sleep 700; return n.getNat)
  modifyEnv (kept.setState · #[t])
elab "asks" : command => do
  let all := kept.getState (← getEnv)
  logInfo m!"ended {← all.mapM fun t => (IO.hasFinished t : BaseIO Bool)}"
-- lsp-edits: first version
import MakesTasks
theorem first : 1 = 1 := rfl
keeps_a_task 1
asks
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import MakesTasks
theorem first : 1 = 1 := rfl
keeps_a_task 2
asks
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import MakesTasks
theorem first : 1 = 1 := rfl
keeps_a_task 3
asks
theorem last : 3 = 3 := rfl
