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
-- (linters run in whatever order, and what they say would go by that: this one waits until the name is noted)
elab "noted " x:ident : command => do
  for _ in [0:20000] do
    if (← names.get).contains x.getId then return
    IO.sleep 1
  throwError "nobody notes {x.getId}"
-- lsp-edits: first version
import SaysInOrder
-- lsp-edits: after the same edits
theorem flagg : 1 = 1 := rfl
noted flagg
theorem a1 (a b : Nat) : a + b = b + a := by omega
noted a1
theorem a2 (a b : Nat) : a + b = b + a := by omega
noted a2
theorem a3 (a b : Nat) : a + b = b + a := by omega
noted a3
theorem a4 (a b : Nat) : a + b = b + a := by omega
noted a4
theorem a5 (a b : Nat) : a + b = b + a := by omega
noted a5
theorem a6 (a b : Nat) : a + b = b + a := by omega
noted a6
theorem a7 (a b : Nat) : a + b = b + a := by omega
noted a7
theorem a8 (a b : Nat) : a + b = b + a := by omega
noted a8
theorem a9 (a b : Nat) : a + b = b + a := by omega
noted a9
theorem a10 (a b : Nat) : a + b = b + a := by omega
noted a10
theorem a11 (a b : Nat) : a + b = b + a := by omega
noted a11
theorem a12 (a b : Nat) : a + b = b + a := by omega
noted a12
theorem a13 (a b : Nat) : a + b = b + a := by omega
noted a13
theorem a14 (a b : Nat) : a + b = b + a := by omega
noted a14
theorem a15 (a b : Nat) : a + b = b + a := by omega
noted a15
theorem a16 (a b : Nat) : a + b = b + a := by omega
noted a16
theorem a17 (a b : Nat) : a + b = b + a := by omega
noted a17
theorem a18 (a b : Nat) : a + b = b + a := by omega
noted a18
theorem a19 (a b : Nat) : a + b = b + a := by omega
noted a19
theorem a20 (a b : Nat) : a + b = b + a := by omega
noted a20
theorem a21 (a b : Nat) : a + b = b + a := by omega
noted a21
theorem a22 (a b : Nat) : a + b = b + a := by omega
noted a22
theorem a23 (a b : Nat) : a + b = b + a := by omega
noted a23
theorem a24 (a b : Nat) : a + b = b + a := by omega
noted a24
theorem a25 (a b : Nat) : a + b = b + a := by omega
noted a25
theorem a26 (a b : Nat) : a + b = b + a := by omega
noted a26
theorem a27 (a b : Nat) : a + b = b + a := by omega
noted a27
theorem a28 (a b : Nat) : a + b = b + a := by omega
noted a28
theorem a29 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import SaysInOrder
-- lsp-edits: after the same edits
theorem flag : 1 = 1 := rfl
noted flag
theorem a1 (a b : Nat) : a + b = b + a := by omega
noted a1
theorem a2 (a b : Nat) : a + b = b + a := by omega
noted a2
theorem a3 (a b : Nat) : a + b = b + a := by omega
noted a3
theorem a4 (a b : Nat) : a + b = b + a := by omega
noted a4
theorem a5 (a b : Nat) : a + b = b + a := by omega
noted a5
theorem a6 (a b : Nat) : a + b = b + a := by omega
noted a6
theorem a7 (a b : Nat) : a + b = b + a := by omega
noted a7
theorem a8 (a b : Nat) : a + b = b + a := by omega
noted a8
theorem a9 (a b : Nat) : a + b = b + a := by omega
noted a9
theorem a10 (a b : Nat) : a + b = b + a := by omega
noted a10
theorem a11 (a b : Nat) : a + b = b + a := by omega
noted a11
theorem a12 (a b : Nat) : a + b = b + a := by omega
noted a12
theorem a13 (a b : Nat) : a + b = b + a := by omega
noted a13
theorem a14 (a b : Nat) : a + b = b + a := by omega
noted a14
theorem a15 (a b : Nat) : a + b = b + a := by omega
noted a15
theorem a16 (a b : Nat) : a + b = b + a := by omega
noted a16
theorem a17 (a b : Nat) : a + b = b + a := by omega
noted a17
theorem a18 (a b : Nat) : a + b = b + a := by omega
noted a18
theorem a19 (a b : Nat) : a + b = b + a := by omega
noted a19
theorem a20 (a b : Nat) : a + b = b + a := by omega
noted a20
theorem a21 (a b : Nat) : a + b = b + a := by omega
noted a21
theorem a22 (a b : Nat) : a + b = b + a := by omega
noted a22
theorem a23 (a b : Nat) : a + b = b + a := by omega
noted a23
theorem a24 (a b : Nat) : a + b = b + a := by omega
noted a24
theorem a25 (a b : Nat) : a + b = b + a := by omega
noted a25
theorem a26 (a b : Nat) : a + b = b + a := by omega
noted a26
theorem a27 (a b : Nat) : a + b = b + a := by omega
noted a27
theorem a28 (a b : Nat) : a + b = b + a := by omega
noted a28
theorem a29 (a b : Nat) : a + b = b + a := by omega
