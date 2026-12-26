-- lsp-edits: module WhoAsksFirst
-- spec 043 FR31: something is worked out of a constant once, by whoever asks first. A program can ask in the command
-- that makes the constant, and take the environment back: what it left is what the commands below are given.
import Lean
open Lean Elab Command Meta
def define (x : Name) (n : Nat) : CoreM Unit :=
  addDecl (.defnDecl {
    name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n
    hints := .regular 1, safety := .safe })
elab "new " x:ident n:num : command => do
  liftCoreM do
    define x.getId 3
    enableRealizationsForConst x.getId
  if n.getNat != 0 then
    let env ← getEnv
    liftTermElabM <| realizeConst x.getId (x.getId ++ `made) (define (x.getId ++ `made) n.getNat)
    setEnv env
elab "made_there " t:ident x:ident : command => do
  liftTermElabM <| realizeConst x.getId (x.getId ++ `made) (define (x.getId ++ `made) 1)
  elabCommand (← `(theorem $t : $(mkIdent (x.getId ++ `made)) = 5 := by rfl))
-- lsp-edits: first version
import WhoAsksFirst
new d 5

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhoAsksFirst
new d 6

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhoAsksFirst
new d 5

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhoAsksFirst
new d 0

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhoAsksFirst
new d 5

theorem between : 1 + 1 = 2 := rfl
made_there it_is d
theorem last (n : Nat) : n + 0 = n := rfl
