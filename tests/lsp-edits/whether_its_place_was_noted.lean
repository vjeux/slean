-- lsp-edits: module RangesThere
-- spec 043 FR31: whether the place of a declaration was noted before something can be worked out of it, or behind
-- that. (Where it is, an edit moves in any environment.)
import Lean
open Lean Elab Command Meta
def number (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
elab "placed " x:ident n:num : command => liftCoreM do
  let at' : DeclarationRanges := { range := ⟨⟨3, 0⟩, 0, ⟨3, 5⟩, 5⟩, selectionRange := ⟨⟨3, 0⟩, 0, ⟨3, 5⟩, 5⟩ }
  number x.getId 3
  if n.getNat == 5 then addDeclarationRanges x.getId at'
  enableRealizationsForConst x.getId
  if n.getNat != 5 then addDeclarationRanges x.getId at'
elab "made_there " t:ident x:ident : command => do
  liftTermElabM <| realizeConst x.getId (x.getId ++ `made) do
    number (x.getId ++ `made) (if (← findDeclarationRanges? x.getId).isSome then 1 else 0)
  elabCommand (← `(theorem $t : $(mkIdent (x.getId ++ `made)) = 1 := by rfl))
-- lsp-edits: first version
import RangesThere
placed d 5

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import RangesThere
placed d 6

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
