-- lsp-edits: module LocksAndCells
-- spec 043 FR39: a linter keeps what it has found out behind a lock that an initializer made (`Std.Mutex`), and a command keeps something in a cell that lies in an extension's state, which has no name. These are two cells, and neither goes by the other: a build that gives commands back doesn't begin anew for it.
-- commands-check: none is built anew
import Lean
import Std.Sync.Mutex
open Lean Elab Command
initialize found : Std.Mutex (Option Nat) ← Std.Mutex.new none
initialize addLinter {
  run := fun _ => do
    let _ ← found.atomically do
      match ← get with
      | some n => return n
      | none => set (some 7); return 7
  name := `keeps_it_behind_a_lock }
initialize seen : EnvExtension (Option (IO.Ref (List Nat))) ← registerEnvExtension (some <$> IO.mkRef [])
elab "notes " n:num : command => do
  let some r := seen.getState (← getEnv) | throwError "no cell"
  unless (← r.get).contains n.getNat do r.modify (n.getNat :: ·)
-- lsp-edits: first version
import LocksAndCells
theorem first : 1 = 1 := rfl
notes 3
theorem a : 1 = 1 := rfl
notes 4
theorem b : 2 = 2 := rfl
theorem c : 3 = 3 := rfl
-- lsp-edits: next version
import LocksAndCells
theorem first : 2 = 2 := rfl
notes 3
theorem a : 1 = 1 := rfl
notes 4
theorem b : 2 = 2 := rfl
theorem c : 3 = 3 := rfl
-- lsp-edits: next version
import LocksAndCells
theorem first : 2 = 2 := rfl
notes 3
notes 5
theorem a : 1 = 1 := rfl
notes 4
theorem b : 2 = 2 := rfl
theorem c : 3 = 3 := rfl
-- lsp-edits: next version
import LocksAndCells
theorem first : 3 = 3 := rfl
notes 3
theorem a : 1 = 1 := rfl
notes 4
theorem b : 2 = 2 := rfl
theorem c : 3 = 3 := rfl
