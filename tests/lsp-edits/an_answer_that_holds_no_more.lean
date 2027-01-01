-- lsp-edits: module Asks
-- spec 043 FR6, FR39: Lean keeps that there's no `Add Foo`, until something changes of a declaration that is as old as the answer. One reducible definition is another now, so as much has changed as before, but what was kept holds no more.
import Lean
open Lean Elab Tactic Meta
/-- Closes a goal `Option Nat` by whether there's an instance of `Add Foo`, asked of type class resolution itself. -/
elab "asks_for_add_foo" : tactic => do
  let r ← synthInstance? (mkApp (mkConst ``Add [0]) (mkConst `Foo))
  closeMainGoal `asks (if r.isSome then toExpr (some 1) else toExpr (none : Option Nat))
-- lsp-edits: first version
import Asks
set_option Elab.async false
def Foo := Nat
def asks : Option Nat := by asks_for_add_foo
def Bar := Nat
attribute [reducible] Bar
theorem one : 1 = 1 := rfl
#eval 5
def finds : Option Nat := by asks_for_add_foo
theorem isNone : finds = none := rfl
#eval finds
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import Asks
set_option Elab.async false
def Foo := Nat
def asks : Option Nat := by asks_for_add_foo
def Bar := Nat
attribute [reducible] Foo
theorem one : 1 = 1 := rfl
#eval 5
def finds : Option Nat := by asks_for_add_foo
theorem isNone : finds = none := rfl
#eval finds
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import Asks
set_option Elab.async false
def Foo := Nat
def asks : Option Nat := by asks_for_add_foo
def Bar := Nat
attribute [reducible] Bar
theorem one : 1 = 1 := rfl
#eval 5
def finds : Option Nat := by asks_for_add_foo
theorem isNone : finds = none := rfl
#eval finds
theorem last : 3 = 3 := rfl
