-- lsp-edits: module KnownCell
-- spec 043 FR39: a command had asked for a cell that no linter writes; after the edit a proof looks for it again and again, without sleeping, and the linter of a new command sets it.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 1
elab "starts_over" : command => pure ()
elab "asks_once" : tactic => do
  if (← kept.get) == 99 then logInfo "never"
elab "looks_for_it" : tactic => do
  while (← kept.get) != 7 do pure ()
  logInfo m!"it's {← kept.get}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then kept.set 7
  name := `sets_it }
-- lsp-edits: first version
import KnownCell
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
theorem waits : 1 = 1 := by asks_once; rfl
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import KnownCell
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
