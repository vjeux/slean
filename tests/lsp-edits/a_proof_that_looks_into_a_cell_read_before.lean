-- lsp-edits: module ReadBefore
-- spec 043 FR39: a proof looks again and again, and without a pause, into a cell that a command had read in the last build too, for what the linter of an `end` below it sets. No linter had used it before.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
elab "reads_it" : command => do
  let n ← kept.get
  logInfo m!"now it's {n}"
elab "looks_for_it" : tactic => do
  while (← kept.get) == 0 do pure ()
  logInfo m!"it's {← kept.get}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then kept.set 7
  name := `sets_it }
-- lsp-edits: first version
import ReadBefore
reads_it
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := rfl
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ReadBefore
reads_it
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ReadBefore
reads_it
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
