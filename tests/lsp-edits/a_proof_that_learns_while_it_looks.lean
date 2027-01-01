-- lsp-edits: module LearnsWhileItLooks
-- spec 043 FR39: a proof looks again and again, and without a pause, for what the linter of an `end` below it sets, and asks the environment for another constant each time.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
elab "looks_for_it" : tactic => do
  let mut i := 0
  while (← kept.get) == 0 do
    i := i + 1
    if (← getEnv).contains (.num `no_such i) then throwError "{i}"
  logInfo m!"it's {← kept.get}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then kept.set 7
  name := `sets_it }
-- lsp-edits: first version
import LearnsWhileItLooks
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := rfl
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LearnsWhileItLooks
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LearnsWhileItLooks
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
