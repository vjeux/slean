-- lsp-edits: module BeginsToNote
-- A linter reads and writes a reference only if there's a constant `flag`: no command's linters had used one, so they run in no order, and by then it's too late. Such a build begins anew.
import Lean
open Lean Elab Command
initialize names : IO.Ref (Array Name) ← IO.mkRef #[]
def beginsToNote : Linter where
  name := `beginsToNote
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration && (← getEnv).contains `flag then
      names.modify (·.push stx[1][1][0].getId)
      logInfoAt stx m!"{← names.get}"
initialize addLinter beginsToNote
-- (linters run in whatever order, and what they say would go by that: this one waits until the first name is noted more often than the second)
elab "noted " x:ident " before " y:ident : command => do
  unless (← getEnv).contains `flag do return
  for _ in [0:20000] do
    let all ← names.get
    if all.count x.getId > all.count y.getId then return
    IO.sleep 1
  throwError "nobody notes {x.getId}"
-- lsp-edits: first version
import BeginsToNote
-- lsp-edits: after the same edits
theorem flagg : 1 = 1 := rfl
noted flagg before a1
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
-- lsp-edits: next version
import BeginsToNote
-- lsp-edits: after the same edits
theorem flag : 1 = 1 := rfl
noted flag before a1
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
-- lsp-edits: next version
import BeginsToNote
-- lsp-edits: after the same edits
theorem flag : 1 = 1 := rfl
noted flag before a1
theorem a1 (a b : Nat) : a + b = b + a := by omega
noted a1 before a2
theorem a2 (a b : Nat) : a + b = b + a := by omega
noted a2 before a3
theorem a3 (a b : Nat) : a + b = b + a := Nat.add_comm a b
noted a3 before a4
theorem a4 (a b : Nat) : a + b = b + a := by omega
noted a4 before a5
theorem a5 (a b : Nat) : a + b = b + a := by omega
noted a5 before a6
theorem a6 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import BeginsToNote
-- lsp-edits: after the same edits
theorem flagg : 1 = 1 := rfl
noted flagg before a1
theorem a1 (a b : Nat) : a + b = b + a := by omega
noted a1 before a2
theorem a2 (a b : Nat) : a + b = b + a := by omega
noted a2 before a3
theorem a3 (a b : Nat) : a + b = b + a := Nat.add_comm a b
noted a3 before a4
theorem a4 (a b : Nat) : a + b = b + a := by omega
noted a4 before a5
theorem a5 (a b : Nat) : a + b = b + a := by omega
noted a5 before a6
theorem a6 (a b : Nat) : a + b = b + a := by omega
