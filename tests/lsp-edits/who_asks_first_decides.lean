-- lsp-edits: module WorksOut
-- A program has a constant worked out for one of the imports' and for one of the file's, by a number that it's given: whoever asks first decides. An edit changes the number, or takes the first one away.
import Lean
open Lean Elab Command Meta
elab "works_out " f:ident n:num : command => liftTermElabM do
  let c := f.getId ++ `mine
  realizeConst f.getId c do
    addDecl <| .defnDecl { name := c, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n.getNat, hints := .abbrev, safety := .safe }
elab "shows_mine " f:ident n:ident : command => do
  let v := match (← getEnv).find? (f.getId ++ `mine) with
    | some (.defnInfo d) => match d.value with
      | .lit (.natVal k) => k
      | _ => 1000
    | _ => 2000
  elabCommand (← `(theorem $n : $(quote v) = $(quote v) := rfl))
-- lsp-edits: first version
import WorksOut
-- lsp-edits: after the same edits
def f (n : Nat) : Nat := n + 1
theorem between : 1 = 1 := rfl
works_out Nat.succ 1
works_out f 1
theorem between2 : 1 = 1 := rfl
works_out Nat.succ 3
works_out f 3
theorem between3 : 1 = 1 := rfl
shows_mine Nat.succ one
shows_mine f two
theorem below : 2 = 2 := rfl
#print one
#print two
-- lsp-edits: next version
import WorksOut
-- lsp-edits: after the same edits
def f (n : Nat) : Nat := n + 1
theorem between : 1 = 1 := rfl
works_out Nat.succ 2
works_out f 2
theorem between2 : 1 = 1 := rfl
works_out Nat.succ 3
works_out f 3
theorem between3 : 1 = 1 := rfl
shows_mine Nat.succ one
shows_mine f two
theorem below : 2 = 2 := rfl
#print one
#print two
-- lsp-edits: next version
import WorksOut
-- lsp-edits: after the same edits
def f (n : Nat) : Nat := n + 1
theorem between : 1 = 1 := rfl
theorem between2 : 1 = 1 := rfl
works_out Nat.succ 3
works_out f 3
theorem between3 : 1 = 1 := rfl
shows_mine Nat.succ one
shows_mine f two
theorem below : 2 = 2 := rfl
#print one
#print two
-- lsp-edits: next version
import WorksOut
-- lsp-edits: after the same edits
def f (n : Nat) : Nat := n + 2
theorem between : 1 = 1 := rfl
works_out f 1
works_out Nat.succ 1
theorem between2 : 1 = 1 := rfl
works_out Nat.succ 3
works_out f 3
theorem between3 : 1 = 1 := rfl
shows_mine Nat.succ one
shows_mine f two
theorem below : 2 = 2 := rfl
#print one
#print two
