-- lsp-edits: module ProofLooks
-- spec 043 FR39: a proof looks again and again for what a linter of a command below it sets. It never rests, so nobody can say that all wait for each other: but that linter would wait for those above it, and one of these for
-- the proof.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
elab "looks_for_it" : tactic => do
  while (← kept.get) == 0 do IO.sleep 5
  logInfo m!"it's {← kept.get}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then kept.set 7
  name := `sets_it }
-- lsp-edits: first version
import ProofLooks
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofLooks
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofLooks
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by looks_for_it; exact rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
