-- lsp-edits: module LooksIntoARegistry
-- spec 043 FR39: a proof looks again and again, and without a pause, into one of Lean's own lists, until the linter of an `end` below it has added to that.
import Lean
open Lean Elab Command
elab "looks_for_it" : tactic => do
  while !(← lintersRef.get).any (·.name == `new_one) do pure ()
  logInfo "it's there"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then lintersRef.modify (·.push { run := fun _ => pure (), name := `new_one })
  name := `sets_it }
-- lsp-edits: first version
import LooksIntoARegistry
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := rfl
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LooksIntoARegistry
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LooksIntoARegistry
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
