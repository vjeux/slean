-- lsp-edits: module SaysWhatWasSaid
-- A linter says how many messages its own command has, and another one writes into a reference: what the command above says is nothing to them. (The linters of a command that was given back found the
-- messages of the last one that ran.)
import Lean
open Lean Elab Command
initialize names : IO.Ref (Array Name) ← IO.mkRef #[]
def counts : Linter where
  name := `counts
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then
      unless (← get).messages.reportedPlusUnreported.isEmpty do logInfoAt stx m!"the command has said something"
def says : Linter where
  name := `says
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration && (← getEnv).contains `flag then
      if (← get).messages.hasErrors then logInfoAt stx "with an error"
def notes : Linter where
  name := `notes
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then names.modify (·.push stx[1][1][0].getId)
initialize addLinter counts
initialize addLinter says
initialize addLinter notes
-- lsp-edits: first version
import SaysWhatWasSaid
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import SaysWhatWasSaid
theorem flag : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by sorry
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import SaysWhatWasSaid
theorem flag : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by exact zzz
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import SaysWhatWasSaid
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by exact yyy
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
