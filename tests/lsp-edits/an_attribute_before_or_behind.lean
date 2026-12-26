-- lsp-edits: module OnlyAnAttribute
-- spec 043 FR31: an attribute that adds a constant can come before a definition is enabled for what is worked out of
-- it later, or behind it.
import Lean
open Lean Meta
def number (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
initialize registerBuiltinAttribute {
  name := `helper_before, descr := "", applicationTime := .afterTypeChecking
  add := fun x _ _ => number (x ++ `helper) 7 }
initialize registerBuiltinAttribute {
  name := `helper_behind, descr := "", applicationTime := .afterCompilation
  add := fun x _ _ => number (x ++ `helper) 7 }
open Elab Command in
elab "made_there " t:ident x:ident : command => do
  liftTermElabM <| realizeConst x.getId (x.getId ++ `made) do
    number (x.getId ++ `made) (if (← getEnv).contains (x.getId ++ `helper) then 1 else 0)
  elabCommand (← `(theorem $t : $(mkIdent (x.getId ++ `made)) = 1 := by rfl))
-- lsp-edits: first version
import OnlyAnAttribute
@[helper_before] def d (n : Nat) : Nat := n + 1

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OnlyAnAttribute
@[helper_behind] def d (n : Nat) : Nat := n + 1

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
