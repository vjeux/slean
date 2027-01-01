-- lsp-edits: module AsksBetween
-- spec 043 FR39: two definitions change places around a question. As many constants and changes came since as before, but one of them is older than the answer now, and a change of it, further down, spoils that. Whether the answer was still there
-- is what the last command defines: nothing shows it otherwise.
import Lean
open Lean Elab Meta Command
def addNat : Expr := mkApp (mkConst ``Add [0]) (mkConst ``Nat)
elab "asks_between " a:ident b:ident : command => do
  elabCommand (← `(def $a := Nat))
  liftTermElabM do discard <| synthInstance? addNat
  elabCommand (← `(def $b := Nat))
/-- Defines `n` as whether `Add Nat` was found among the answers that are kept. -/
elab "defines_whether_kept " n:ident : command => do
  let said ← liftTermElabM <| withOptions (·.setBool `trace.Meta.synthInstance.cache true) do
    discard <| synthInstance? addNat
    let mut said := ""
    for t in (← getTraces) do said := said ++ (← t.msg.toString)
    resetTraceState
    return said
  elabCommand (← `(def $n : Bool := $(mkIdent (if (said.splitOn "cached").length > 1 then ``true else ``false))))
-- lsp-edits: first version
import AsksBetween
set_option Elab.async false
asks_between Foo Bar
theorem between : 3 = 3 := rfl
attribute [reducible] Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
-- lsp-edits: next version
import AsksBetween
set_option Elab.async false
asks_between Bar Foo
theorem between : 3 = 3 := rfl
attribute [reducible] Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
-- lsp-edits: next version
import AsksBetween
set_option Elab.async false
asks_between Foo Bar
theorem between : 3 = 3 := rfl
attribute [reducible] Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
