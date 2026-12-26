-- lsp-edits: module InWhatOrderThere
-- spec 043 FR31: a proof can make constants, on a branch of its own. An edit can make the same ones in another order
-- there.
import Lean
open Lean Elab Command Meta Tactic
def number (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
elab "both " n:num : tactic => do
  let here := (← Term.getDeclName?).getD .anonymous
  let two := if n.getNat == 5 then [here ++ `a, here ++ `b] else [here ++ `b, here ++ `a]
  two.forM (number · 3)
elab "order_of " t:ident x:ident : command => do
  let all ← (← getEnv).getLocalConstantInfos
  let own := all.filterMap fun c => if x.getId.isPrefixOf c.name && c.name != x.getId then some c.name else none
  elabCommand (← `(def $t : String := $(quote (toString own.toList))))
-- lsp-edits: first version
import InWhatOrderThere
theorem x : True := by both 5; trivial

theorem between : 1 + 1 = 2 := rfl
order_of found x
theorem it_is : found = "[x.a, x.b]" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import InWhatOrderThere
theorem x : True := by both 6; trivial

theorem between : 1 + 1 = 2 := rfl
order_of found x
theorem it_is : found = "[x.a, x.b]" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
