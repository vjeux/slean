-- lsp-edits: module WasItThere
-- spec 043 FR31: `realizationEnvContains` says whether a constant was there when something could be worked out of
-- another one.
import Lean
open Lean Elab Command
def number (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
elab "both " x:ident y:ident n:num : command => liftCoreM do
  number x.getId 3
  if n.getNat == 5 then number y.getId 3
  enableRealizationsForConst x.getId
  if n.getNat != 5 then number y.getId 3
elab "was_there " t:ident x:ident y:ident : command => do
  let is := (← getEnv).realizationEnvContains x.getId y.getId
  elabCommand (← `(def $t : Bool := $(quote is)))
-- lsp-edits: first version
import WasItThere
both d e 5

theorem between : 1 + 1 = 2 := rfl
was_there found d e
theorem it_is : found = true := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WasItThere
both d e 6

theorem between : 1 + 1 = 2 := rfl
was_there found d e
theorem it_is : found = true := rfl
theorem last (n : Nat) : n + 0 = n := rfl
