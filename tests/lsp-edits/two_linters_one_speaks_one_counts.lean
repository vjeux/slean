-- lsp-edits: module TwoLinters
-- One linter says something only if there's a constant `flag`; the other one puts each theorem's name into a reference and says at the last one how many there are and in which order.
import Lean
open Lean Elab Command
initialize names : IO.Ref (Array Name) ← IO.mkRef #[]
def speaks : Linter where
  name := `speaks
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then
      if (← getEnv).contains `flag then logInfoAt stx m!"it speaks"
def notes : Linter where
  name := `notes
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      names.modify (·.push name)
      if name == `last then logInfo m!"{← names.get}"
initialize addLinter speaks
initialize addLinter notes
-- lsp-edits: first version
import TwoLinters
-- lsp-edits: after the same edits
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
theorem a7 (a b : Nat) : a + b = b + a := by omega
theorem last (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import TwoLinters
-- lsp-edits: after the same edits
theorem flag : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
theorem a7 (a b : Nat) : a + b = b + a := by omega
theorem last (a b : Nat) : a + b = b + a := by omega
