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
-- (linters run in whatever order, and which one is the third would go by that: this one waits until so many are counted)
elab "counted " n:num : command => do
  for _ in [0:20000] do
    if (← seen.get) ≥ n.getNat then return
    IO.sleep 1
  throwError "nobody counts {n.getNat}"
-- lsp-edits: first version
import CountsOnce
-- lsp-edits: after the same edits
theorem say : 1 = 1 := rfl
counted 1
theorem a : 1 = 1 := rfl
counted 2
theorem b : 1 = 1 := rfl
counted 3
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import CountsOnce
-- lsp-edits: after the same edits
theorem says : 1 = 1 := rfl
counted 1
theorem a : 1 = 1 := rfl
counted 2
theorem b : 1 = 1 := rfl
counted 3
theorem c : 1 = 1 := rfl
