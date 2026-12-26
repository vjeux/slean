-- lsp-edits: module InWhatOrder
-- spec 043 FR31: who goes through all constants of the file sees them in the order in which they came. An edited
-- command can add the same ones in another.
import Lean
open Lean Elab Command Meta
def number (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
elab "both " x:ident y:ident n:num : command => liftCoreM do
  let two := if n.getNat == 5 then [x.getId, y.getId] else [y.getId, x.getId]
  two.forM (number · 3)
elab "first_of " t:ident : command => do
  let all ← (← getEnv).getLocalConstantInfos
  let found := match all[0]? with | some c => c.name.toString | none => "none"
  elabCommand (← `(def $t : String := $(quote found)))
-- lsp-edits: first version
import InWhatOrder
both d e 5

theorem between : 1 + 1 = 2 := rfl
first_of found
theorem it_is : found = "d" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import InWhatOrder
both d e 6

theorem between : 1 + 1 = 2 := rfl
first_of found
theorem it_is : found = "d" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
