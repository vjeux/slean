-- lsp-edits: module InWhichEnv
-- spec 043 FR31: what is worked out of a constant later is worked out in the environment that it was enabled in. A
-- `simp` theorem was there or not, and none is before the command and behind it.
import Lean
open Lean Elab Command Meta
elab "by_hand " x:ident : command => liftCoreM do
  addDecl (.defnDecl {
    name := x.getId, levelParams := [], type := mkConst ``Nat, value := mkNatLit 3
    hints := .regular 1, safety := .safe })
elab "enable " x:ident t:ident n:num : command => do
  elabCommand (← `(section))
  if n.getNat == 5 then elabCommand (← `(attribute [local simp] $t))
  liftCoreM <| enableRealizationsForConst x.getId
  elabCommand (← `(end))
elab "made_there " y:ident x:ident t:ident : command => do
  liftTermElabM <| realizeConst x.getId (x.getId ++ `made) do
    let has := (← getSimpTheorems).isLemma (.decl t.getId)
    addDecl (.defnDecl {
      name := x.getId ++ `made, levelParams := [], type := mkConst ``Nat
      value := mkNatLit (if has then 1 else 0), hints := .regular 1, safety := .safe })
  elabCommand (← `(theorem $y : $(mkIdent (x.getId ++ `made)) = 1 := by rfl))
-- lsp-edits: first version
import InWhichEnv
opaque seven : Nat
axiom is_seven : seven = 7
by_hand d
enable d is_seven 5

theorem between : 1 + 1 = 2 := rfl
made_there it_is d is_seven
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import InWhichEnv
opaque seven : Nat
axiom is_seven : seven = 7
by_hand d
enable d is_seven 6

theorem between : 1 + 1 = 2 := rfl
made_there it_is d is_seven
theorem last (n : Nat) : n + 0 = n := rfl
