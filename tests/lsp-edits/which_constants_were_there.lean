-- lsp-edits: module InWhichOrder
-- spec 043 FR31: what is worked out of a constant later is worked out in the environment that it was enabled in. A
-- constant that the same command added before is there, one that it added behind it is not. The file has both either
-- way.
import Lean
open Lean Elab Command Meta
def number (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
elab "both " x:ident y:ident n:num : command => liftCoreM do
  number x.getId 3
  if n.getNat == 5 then number y.getId 3
  enableRealizationsForConst x.getId
  if n.getNat != 5 then number y.getId 3
elab "made_there " t:ident x:ident y:ident : command => do
  liftTermElabM <| realizeConst x.getId (x.getId ++ `made) do
    number (x.getId ++ `made) (if (← getEnv).contains y.getId then 1 else 0)
  elabCommand (← `(theorem $t : $(mkIdent (x.getId ++ `made)) = 1 := by rfl))
-- lsp-edits: first version
import InWhichOrder
both d e 5

theorem between : 1 + 1 = 2 := rfl
made_there it_is d e
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import InWhichOrder
both d e 6

theorem between : 1 + 1 = 2 := rfl
made_there it_is d e
theorem last (n : Nat) : n + 0 = n := rfl
