-- lsp-edits: module CellInAState
-- spec 043 FR39: a command leaves a cell of its own in the environment. A proof further down finds it there and looks into it again and again, until a linter of a command below that has written it.
import Lean
open Lean Elab Command
initialize there : EnvExtension (Option (IO.Ref Nat)) ← registerEnvExtension (pure none)
elab "makes_one" : command => do
  let r ← IO.mkRef 0
  modifyEnv fun env => there.setState env (some r)
elab "looks_into_it" : tactic => do
  let some r := there.getState (← getEnv) | logInfo "none"
  while (← r.get) == 0 do pure ()
  logInfo m!"it's {← r.get}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then
      if let some r := there.getState (← getEnv) then r.set 7
  name := `sets_it }
-- lsp-edits: first version
import CellInAState
makes_one
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import CellInAState
makes_one
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_into_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import CellInAState
makes_one
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
