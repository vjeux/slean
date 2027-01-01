-- lsp-edits: module AsksOnce
-- spec 043 FR39: a definition stands below a question now, which it stood above. So its change, further down, spoils the answer no more; and the command with the question is given back in between.
import Lean
open Lean Elab Meta Command
def addNat : Expr := mkApp (mkConst ``Add [0]) (mkConst ``Nat)
elab "asks" : command => liftTermElabM do discard <| synthInstance? addNat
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
import AsksOnce
set_option Elab.async false
def Foo := Nat
theorem first : 1 = 1 := rfl
asks
theorem second : 2 = 2 := rfl
attribute [reducible] Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
-- lsp-edits: next version
import AsksOnce
set_option Elab.async false
theorem first : 1 = 1 := rfl
asks
theorem second : 2 = 2 := rfl
def Foo := Nat
attribute [reducible] Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
-- lsp-edits: next version
import AsksOnce
set_option Elab.async false
def Foo := Nat
theorem first : 1 = 1 := rfl
asks
theorem second : 2 = 2 := rfl
attribute [reducible] Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
