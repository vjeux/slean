-- lsp-edits: module LooksNow
-- A linter looks at what the command says of its terms, and says how much that is, only if there's a constant `flag`: it hadn't looked before.
import Lean
open Lean Elab Command
def looksNow : Linter where
  name := `looksNow
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration && (← getEnv).contains `flag then
      let trees ← getInfoTrees
      let n := trees.foldl (init := 0) fun n t => t.foldInfo (init := n) fun _ _ n => n + 1
      if n > 3 then logInfoAt stx m!"it says something of terms"
initialize addLinter looksNow
-- lsp-edits: first version
import LooksNow
theorem flagg : 1 = 1 := rfl
theorem a (a b : Nat) : a + b = b + a := by omega
theorem b (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import LooksNow
theorem flag : 1 = 1 := rfl
theorem a (a b : Nat) : a + b = b + a := by omega
theorem b (a b : Nat) : a + b = b + a := by omega
