-- lsp-edits: module LooksWithoutAPause
-- spec 043 FR39: the edit has a proof look again and again for what the linter of a command below it sets, and it never sleeps. Nothing that it calls tells that it waits, but that it asks for one cell twice and has learnt
-- nothing in between.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
elab "looks_for_it" : tactic => do
  while (← kept.get) == 0 do pure ()
  logInfo m!"it's {← kept.get}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then kept.set 7
  name := `sets_it }
-- lsp-edits: first version
import LooksWithoutAPause
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LooksWithoutAPause
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LooksWithoutAPause
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
