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
-- (linters run in whatever order, and what they say would go by that: this one waits until the first name is noted more often than the second)
elab "noted " x:ident " before " y:ident : command => do
  for _ in [0:20000] do
    let all ← names.get
    if all.count x.getId > all.count y.getId then return
    IO.sleep 1
  throwError "nobody notes {x.getId}"
-- lsp-edits: first version
import TwoLinters
-- lsp-edits: after the same edits
theorem flagg : 1 = 1 := rfl
noted flagg before nobody
theorem a1 (a b : Nat) : a + b = b + a := by omega
noted a1 before a2
theorem a2 (a b : Nat) : a + b = b + a := by omega
noted a2 before a3
theorem a3 (a b : Nat) : a + b = b + a := by omega
noted a3 before a4
theorem a4 (a b : Nat) : a + b = b + a := by omega
noted a4 before a5
theorem a5 (a b : Nat) : a + b = b + a := by omega
noted a5 before a6
theorem a6 (a b : Nat) : a + b = b + a := by omega
noted a6 before a7
theorem a7 (a b : Nat) : a + b = b + a := by omega
noted a7 before last
theorem last (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import TwoLinters
-- lsp-edits: after the same edits
theorem flag : 1 = 1 := rfl
noted flag before nobody
theorem a1 (a b : Nat) : a + b = b + a := by omega
noted a1 before a2
theorem a2 (a b : Nat) : a + b = b + a := by omega
noted a2 before a3
theorem a3 (a b : Nat) : a + b = b + a := by omega
noted a3 before a4
theorem a4 (a b : Nat) : a + b = b + a := by omega
noted a4 before a5
theorem a5 (a b : Nat) : a + b = b + a := by omega
noted a5 before a6
theorem a6 (a b : Nat) : a + b = b + a := by omega
noted a6 before a7
theorem a7 (a b : Nat) : a + b = b + a := by omega
noted a7 before last
theorem last (a b : Nat) : a + b = b + a := by omega
