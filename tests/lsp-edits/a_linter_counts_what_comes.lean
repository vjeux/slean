-- lsp-edits: module CountsWhatComes
-- spec 043 FR21, FR39: a stateful linter hands on how many theorems there were, and the name of the last one. A command that begins with `#check` has it say that. So where an edit puts one more in, each below has to
-- pass the new number on, and the ones that say it say another one.
import Lean
open Lean Elab Command
structure Seen where
  count : Nat := 0
  last : Name := .anonymous
initialize
  let _ ← registerStatefulLinter (σ := Seen) (τ := Name) {}
    (pre := fun stx _ _ => do
      if stx.isOfKind ``Parser.Command.declaration && stx[1].isOfKind ``Parser.Command.theorem then
        return some (stx[1][1][0].getId)
      return none)
    (post := fun stx seen name _ _ => do
      if stx.isOfKind ``Parser.Command.check then logInfoAt stx m!"{seen.count} by now, the last of them {seen.last}"
      match name with
      | some name => return { count := seen.count + 1, last := name }
      | none => return seen)
-- lsp-edits: first version
import CountsWhatComes
theorem a : 1 = 1 := rfl
theorem b : 2 = 2 := rfl
def one := 1
#check one
theorem c : a = a := rfl
def two := 2
theorem d : b = b := rfl
#check two
def three := 3
-- lsp-edits: next version
import CountsWhatComes
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
def one := 1
#check one
theorem c : a = a := rfl
def two := 2
theorem d : b = b := rfl
#check two
def three := 3
-- lsp-edits: next version
import CountsWhatComes
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
def one := 1
#check one
theorem c : a = a := rfl
def two := 2
theorem d : b = b := rfl
#check two
def three := 3
-- lsp-edits: next version
import CountsWhatComes
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
def b : 2 = 2 := rfl
def one := 1
#check one
theorem c : a = a := rfl
def two := 2
theorem d : b = b := rfl
#check two
def three := 3
-- lsp-edits: next version
import CountsWhatComes
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
def b : 2 = 2 := rfl
def one := 1
#check one
theorem c : a = a := rfl
def two := 2
theorem d' : b = b := rfl
#check two
def three := 3
-- lsp-edits: next version
import CountsWhatComes
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
def b : 2 = 2 := rfl
def one := 1
theorem c : a = a := rfl
def two := 2
theorem d' : b = b := rfl
#check two
def three := 3
-- lsp-edits: next version
import CountsWhatComes
#check Nat
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
def b : 2 = 2 := rfl
def one := 1
theorem c : a = a := rfl
def two := 2
theorem d' : b = b := rfl
#check two
def three := 3
