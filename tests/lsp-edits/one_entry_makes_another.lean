-- lsp-edits: module TagsAnother
-- spec 043 FR31, FR40: a function of a program's own makes an entry of one of Lean's tables out of another one, which an edit changes. A command below asks for the first by its name.
import Lean
open Lean Elab Command
elab "tags_b_as_a" : command =>
  modifyEnv fun env => defeqAttr.ext.modifyState (asyncDecl := `b) env fun s => if s.contains `a then s.insert `b else s
elab "is_b_tagged" : command => do
  let n := if defeqAttr.hasTag (← getEnv) `b then 1 else 0
  elabCommand (← `(def $(mkIdent `found) : Nat := $(quote n)))
-- lsp-edits: first version
import TagsAnother
theorem a : 1 = 1 := by exact rfl
def b : Nat := 1
tags_b_as_a
is_b_tagged
theorem below : found = found := rfl
#print found
-- lsp-edits: next version
import TagsAnother
theorem a : 1 = 1 := rfl
def b : Nat := 1
tags_b_as_a
is_b_tagged
theorem below : found = found := rfl
#print found
-- lsp-edits: next version
import TagsAnother
theorem a : 1 = 1 := by simp only
def b : Nat := 1
tags_b_as_a
is_b_tagged
theorem below : found = found := rfl
#print found
