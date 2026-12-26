-- lsp-edits: module WithOptions
-- spec 043 FR31: Lean keeps with a constant of the file the environment and the options that something is worked out
-- of it in later. An edited command can leave other options, and all else the same.
import Lean
open Lean Elab Command Meta
elab "by_hand " x:ident : command => liftCoreM do
  addDecl (.defnDecl {
    name := x.getId, levelParams := [], type := mkConst ``Nat, value := mkNatLit 3
    hints := .regular 1, safety := .safe })
elab "enable " x:ident n:num : command => do
  liftCoreM <| withOptions (·.set `maxRecDepth n.getNat) <| enableRealizationsForConst x.getId
elab "made_there " y:ident x:ident : command => do
  liftTermElabM <| realizeConst x.getId (x.getId ++ `made) do
    let n := maxRecDepth.get (← getOptions)
    addDecl (.defnDecl {
      name := x.getId ++ `made, levelParams := [], type := mkConst ``Nat, value := mkNatLit n
      hints := .regular 1, safety := .safe })
  elabCommand (← `(theorem $y : $(mkIdent (x.getId ++ `made)) = 777 := by rfl))
-- lsp-edits: first version
import WithOptions
by_hand d
enable d 777

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WithOptions
by_hand d
enable d 778

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WithOptions
by_hand d
enable d 777

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
