-- lsp-edits: module MarksUnseen
-- spec 043 FR39: a program notes a change of a name, as Lean does where something is made reducible, and never asks whether there is such a constant. Which answers that spoils goes by when the constant came, if it did.
import Lean
open Lean Elab Meta Command
def addNat : Expr := mkApp (mkConst ``Add [0]) (mkConst ``Nat)
elab "asks" : command => liftTermElabM do discard <| synthInstance? addNat
/-- What `setReducibilityStatusCore` does first, which is private. -/
elab "marks " n:ident : command => modifyEnv fun env => env.logDeclChange n.getId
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
import MarksUnseen
set_option Elab.async false
asks
def Bar := Nat
theorem between : 3 = 3 := rfl
marks Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
-- lsp-edits: next version
import MarksUnseen
set_option Elab.async false
asks
def Foo := Nat
theorem between : 3 = 3 := rfl
marks Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
-- lsp-edits: next version
import MarksUnseen
set_option Elab.async false
asks
def Bar := Nat
theorem between : 3 = 3 := rfl
marks Foo
defines_whether_kept isKept
theorem last : 4 = 4 := rfl
#eval isKept
