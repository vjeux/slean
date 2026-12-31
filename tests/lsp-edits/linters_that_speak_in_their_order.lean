-- lsp-edits: module SaysInOrder
-- A linter puts each theorem's name into a reference and says all of them if there's a constant `flag`: the linters of a command that is there again say something, so the whole command runs.
import Lean
open Lean Elab Command
initialize names : IO.Ref (Array Name) ← IO.mkRef #[]
def saysInOrder : Linter where
  name := `saysInOrder
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      names.modify fun all => if all.contains name then all else all.push name
      if (← getEnv).contains `flag then logInfoAt stx m!"{← names.get}"
initialize addLinter saysInOrder
-- lsp-edits: first version
import SaysInOrder
-- lsp-edits: after the same edits
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
theorem a7 (a b : Nat) : a + b = b + a := by omega
theorem a8 (a b : Nat) : a + b = b + a := by omega
theorem a9 (a b : Nat) : a + b = b + a := by omega
theorem a10 (a b : Nat) : a + b = b + a := by omega
theorem a11 (a b : Nat) : a + b = b + a := by omega
theorem a12 (a b : Nat) : a + b = b + a := by omega
theorem a13 (a b : Nat) : a + b = b + a := by omega
theorem a14 (a b : Nat) : a + b = b + a := by omega
theorem a15 (a b : Nat) : a + b = b + a := by omega
theorem a16 (a b : Nat) : a + b = b + a := by omega
theorem a17 (a b : Nat) : a + b = b + a := by omega
theorem a18 (a b : Nat) : a + b = b + a := by omega
theorem a19 (a b : Nat) : a + b = b + a := by omega
theorem a20 (a b : Nat) : a + b = b + a := by omega
theorem a21 (a b : Nat) : a + b = b + a := by omega
theorem a22 (a b : Nat) : a + b = b + a := by omega
theorem a23 (a b : Nat) : a + b = b + a := by omega
theorem a24 (a b : Nat) : a + b = b + a := by omega
theorem a25 (a b : Nat) : a + b = b + a := by omega
theorem a26 (a b : Nat) : a + b = b + a := by omega
theorem a27 (a b : Nat) : a + b = b + a := by omega
theorem a28 (a b : Nat) : a + b = b + a := by omega
theorem a29 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import SaysInOrder
-- lsp-edits: after the same edits
theorem flag : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
theorem a4 (a b : Nat) : a + b = b + a := by omega
theorem a5 (a b : Nat) : a + b = b + a := by omega
theorem a6 (a b : Nat) : a + b = b + a := by omega
theorem a7 (a b : Nat) : a + b = b + a := by omega
theorem a8 (a b : Nat) : a + b = b + a := by omega
theorem a9 (a b : Nat) : a + b = b + a := by omega
theorem a10 (a b : Nat) : a + b = b + a := by omega
theorem a11 (a b : Nat) : a + b = b + a := by omega
theorem a12 (a b : Nat) : a + b = b + a := by omega
theorem a13 (a b : Nat) : a + b = b + a := by omega
theorem a14 (a b : Nat) : a + b = b + a := by omega
theorem a15 (a b : Nat) : a + b = b + a := by omega
theorem a16 (a b : Nat) : a + b = b + a := by omega
theorem a17 (a b : Nat) : a + b = b + a := by omega
theorem a18 (a b : Nat) : a + b = b + a := by omega
theorem a19 (a b : Nat) : a + b = b + a := by omega
theorem a20 (a b : Nat) : a + b = b + a := by omega
theorem a21 (a b : Nat) : a + b = b + a := by omega
theorem a22 (a b : Nat) : a + b = b + a := by omega
theorem a23 (a b : Nat) : a + b = b + a := by omega
theorem a24 (a b : Nat) : a + b = b + a := by omega
theorem a25 (a b : Nat) : a + b = b + a := by omega
theorem a26 (a b : Nat) : a + b = b + a := by omega
theorem a27 (a b : Nat) : a + b = b + a := by omega
theorem a28 (a b : Nat) : a + b = b + a := by omega
theorem a29 (a b : Nat) : a + b = b + a := by omega
