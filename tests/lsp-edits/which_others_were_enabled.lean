-- lsp-edits: module WhichWereEnabled
-- spec 043 FR31: the environment that a constant was enabled in also says of which other constants something can be
-- worked out.
import Lean
open Lean Elab Command Meta
def number (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
elab "both " x:ident y:ident n:num : command => liftCoreM do
  number x.getId 3
  number y.getId 3
  let two := if n.getNat == 5 then [y.getId, x.getId] else [x.getId, y.getId]
  two.forM enableRealizationsForConst
elab "made_there " t:ident x:ident y:ident : command => do
  liftTermElabM <| realizeConst x.getId (x.getId ++ `made) do
    number (x.getId ++ `made) (if (← getEnv).areRealizationsEnabledForConst y.getId then 1 else 0)
  elabCommand (← `(theorem $t : $(mkIdent (x.getId ++ `made)) = 1 := by rfl))
-- lsp-edits: first version
import WhichWereEnabled
both d e 5

theorem between : 1 + 1 = 2 := rfl
made_there it_is d e
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhichWereEnabled
both d e 6

theorem between : 1 + 1 = 2 := rfl
made_there it_is d e
theorem last (n : Nat) : n + 0 = n := rfl
