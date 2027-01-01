-- lsp-edits: module AsksForPlaces
-- spec 043 FR39: an edit moves some of the commands by a line, and those further down not at all. These ask where one of the first stands: by its name, or by going through all of them.
import Lean
open Lean Elab Command
elab "line_of " x:ident " is " y:ident : command => do
  let some r ← findDeclarationRanges? x.getId | throwError "it stands nowhere"
  elabCommand (← `(def $y : Nat := $(quote r.range.pos.line)))
elab "all_lines_are " y:ident : command => do
  let all := declRangeExt.getState (← getEnv)
  let n := all.foldl (fun n _ r => n + r.range.pos.line) 0
  elabCommand (← `(def $y : Nat := $(quote n)))
elab "docs_are_at " y:ident : command => do
  let n := (getMainModuleDoc (← getEnv)).foldl (fun n d => n + d.declarationRange.pos.line) 0
  elabCommand (← `(def $y : Nat := $(quote n)))
-- lsp-edits: first version
import AsksForPlaces
theorem before : 1 = 1 := rfl
/-! a text -/
def a : Nat := 1

theorem between : 2 = 2 := rfl

line_of a is found
theorem t1 : found = found := rfl
all_lines_are all
theorem t2 : all = all := rfl
docs_are_at docs
theorem t3 : docs = docs := rfl
#print found
#print all
#print docs
-- lsp-edits: next version
import AsksForPlaces
theorem before : 1 = 1 := rfl

/-! a text -/
def a : Nat := 1
theorem between : 2 = 2 := rfl

line_of a is found
theorem t1 : found = found := rfl
all_lines_are all
theorem t2 : all = all := rfl
docs_are_at docs
theorem t3 : docs = docs := rfl
#print found
#print all
#print docs
-- lsp-edits: next version
import AsksForPlaces
theorem before : 1 = 1 := rfl


/-! a text -/
def a : Nat := 1
theorem between : 2 = 2 := rfl
line_of a is found
theorem t1 : found = found := rfl
all_lines_are all
theorem t2 : all = all := rfl
docs_are_at docs
theorem t3 : docs = docs := rfl
#print found
#print all
#print docs
