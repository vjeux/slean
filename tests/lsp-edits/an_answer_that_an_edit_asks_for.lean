-- lsp-edits: module MakesReducible
-- spec 043 FR6, FR39: the edited command asks for `Add Foo` itself, behind the change. Which answer is kept is another then, and the command below reads that alone.
import Lean
open Lean Elab Tactic Meta
/-- Closes a goal `Option Nat` by whether there's an instance of `Add Foo`, asked of type class resolution itself. -/
elab "asks_for_add_foo" : tactic => do
  let r ← synthInstance? (mkApp (mkConst ``Add [0]) (mkConst `Foo))
  closeMainGoal `asks (if r.isSome then toExpr (some 1) else toExpr (none : Option Nat))
/-- Makes that definition reducible, and asks for `Add Foo` at once. -/
elab "makes_reducible " n:ident : command => Command.liftTermElabM do
  setReducibleAttribute n.getId
  discard <| synthInstance? (mkApp (mkConst ``Add [0]) (mkConst `Foo))
-- lsp-edits: first version
import MakesReducible
set_option Elab.async false
def Foo := Nat
def Bar := Nat
makes_reducible Bar
def finds : Option Nat := by asks_for_add_foo
#eval finds
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import MakesReducible
set_option Elab.async false
def Foo := Nat
def Bar := Nat
makes_reducible Foo
def finds : Option Nat := by asks_for_add_foo
#eval finds
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import MakesReducible
set_option Elab.async false
def Foo := Nat
def Bar := Nat
makes_reducible Bar
def finds : Option Nat := by asks_for_add_foo
#eval finds
theorem last : 3 = 3 := rfl
