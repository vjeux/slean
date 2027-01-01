-- lsp-edits: module TakesItsTime
-- spec 043 FR39: the edit has a proof take its time, and then it finds in a cell what the linter of a command below it has set. In a build that's given its commands that linter waits for those above it, and one of these
-- for the proof: so that build ends as the proof falls asleep, and is made once more.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
elab "looks_later" : tactic => do
  IO.sleep 700
  logInfo m!"it's {← kept.get}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then kept.set 7
  name := `sets_it }
-- lsp-edits: first version
import TakesItsTime
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import TakesItsTime
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_later; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import TakesItsTime
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
