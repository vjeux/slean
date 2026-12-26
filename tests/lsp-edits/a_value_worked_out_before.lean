-- lsp-edits: module WhoAsksFirst
-- spec 043 FR31: Lean specializes `realizeValue` for a program that uses it, whose code then reads the private map of
-- what was worked out itself.
import Lean
open Lean Elab Command Meta
structure Key where
  n : Nat
deriving BEq, Hashable, TypeName
structure Answer where
  n : Nat
deriving TypeName
def define (x : Name) (n : Nat) : CoreM Unit :=
  addDecl (.defnDecl {
    name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n
    hints := .regular 1, safety := .safe })
elab "new " x:ident n:num : command => do
  liftCoreM do
    define x.getId 3
    enableRealizationsForConst x.getId
  if n.getNat != 0 then
    let _ ← liftTermElabM <| realizeValue x.getId (Key.mk 0) (do return Answer.mk n.getNat)
elab "answer " t:ident x:ident : command => do
  let a ← liftTermElabM <| realizeValue x.getId (Key.mk 0) (do return Answer.mk 1)
  elabCommand (← `(theorem $t : $(quote a.n) = 5 := by rfl))
-- lsp-edits: first version
import WhoAsksFirst
new d 5

theorem between : 1 + 1 = 2 := rfl
answer it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhoAsksFirst
new d 6

theorem between : 1 + 1 = 2 := rfl
answer it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhoAsksFirst
new d 5

theorem between : 1 + 1 = 2 := rfl
answer it_is d
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WhoAsksFirst
new d 0

theorem between : 1 + 1 = 2 := rfl
answer it_is d
theorem last (n : Nat) : n + 0 = n := rfl
