-- lsp-edits: module ReadsCommands
-- spec 043 FR39: what a linter says goes by a reference that commands write, which only the time says what's in it: the commands between two of these take 60 ms each time.
import Lean
open Lean Elab Command
initialize count : IO.Ref Nat ← IO.mkRef 0
elab "bump" : command => count.modify (· + 1)
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration then logInfoAt stx m!"{← count.get} so far"
  name := `says_the_count }
-- lsp-edits: first version
import ReadsCommands
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
run_cmd IO.sleep 60
bump
theorem b : 1 = 1 := rfl
run_cmd IO.sleep 60
bump
theorem c : 1 = 1 := rfl
run_cmd IO.sleep 60
bump
theorem d : 1 = 1 := rfl
-- lsp-edits: next version
import ReadsCommands
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
run_cmd IO.sleep 60
bump
theorem b : 1 = 1 := by rfl
run_cmd IO.sleep 60
bump
theorem c : 1 = 1 := rfl
run_cmd IO.sleep 60
bump
theorem d : 1 = 1 := rfl
-- lsp-edits: next version
import ReadsCommands
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
run_cmd IO.sleep 60
bump
theorem b : 1 = 1 := by rfl
run_cmd IO.sleep 60
bump
theorem c : 1 = 1 := by rfl
run_cmd IO.sleep 60
bump
theorem d : 1 = 1 := rfl
