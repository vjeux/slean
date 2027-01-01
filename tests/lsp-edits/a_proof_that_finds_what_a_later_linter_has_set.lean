-- lsp-edits: module ProofReadsLater
-- spec 043 FR39: a proof takes its time, and then finds in a cell what a linter of a command below it has set, which had time for that since it waits for nothing. Where the linters run one behind the other, that one would wait for
-- those above it, and one of these for this proof.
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
import ProofReadsLater
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_later; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofReadsLater
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by looks_later; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofReadsLater
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by looks_later; exact rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
