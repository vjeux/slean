-- lsp-edits: module ReadsLate
-- spec 043 FR39: a command that's given back and says something runs again beside those below it, and one of these writes a reference that it reads: from nothing it reads that before.
import Lean
open Lean Elab Command
initialize x : IO.Ref Nat ← IO.mkRef 0
initialize y : IO.Ref Nat ← IO.mkRef 0
elab "shows" : command => do IO.sleep 700; logInfo m!"x is {← x.get}"
elab "shows_y" : command => do IO.sleep 700; logInfo m!"y is {← y.get}"
elab "sets " n:num : command => x.set n.getNat
def notes : Linter where
  name := `notes
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then y.modify (· + 1)
initialize addLinter notes
-- lsp-edits: first version
import ReadsLate
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := rfl
shows
theorem b : 1 = 1 := rfl
sets 5
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import ReadsLate
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by rfl
shows
theorem b : 1 = 1 := rfl
sets 5
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import ReadsLate
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by decide
shows
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import ReadsLate
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by rfl
shows
theorem b : 1 = 1 := rfl
sets 6
theorem c : 1 = 1 := rfl
