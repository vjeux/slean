-- lsp-edits: module CountsOnce
-- A linter counts the theorems in a reference and says something of the third one if there's a constant `says`. Where that one runs again alone and says something, all linters run again, and it counts a second time.
import Lean
open Lean Elab Command
initialize seen : IO.Ref Nat ← IO.mkRef 0
def third : Linter where
  name := `third
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then
      let n ← seen.modifyGet fun n => (n + 1, n + 1)
      if n == 3 && (← getEnv).contains `says then logInfo m!"there are three"
initialize addLinter third
-- lsp-edits: first version
import CountsOnce
-- lsp-edits: after the same edits
theorem say : 1 = 1 := rfl
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import CountsOnce
-- lsp-edits: after the same edits
theorem says : 1 = 1 := rfl
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
