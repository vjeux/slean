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
-- lsp-edits: first version
import BeginsToNote
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import BeginsToNote
theorem flag : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import BeginsToNote
theorem flag : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import BeginsToNote
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
