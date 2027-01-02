-- lsp-edits: module OneAsksAnother
-- spec 043 FR21, FR39: one stateful linter says by what another one hands on and by what that one found before it. And one that hands on a function, which is no data, so that nothing below it is known from one version to the next.
import Lean
open Lean Elab Command
initialize names : StatefulLinter (Array Name) Nat ←
  registerStatefulLinter (σ := Array Name) (τ := Nat) #[]
    (pre := fun stx _ _ => return some stx.getArgs.size)
    (post := fun stx all _ _ _ => do
      if stx.isOfKind ``Parser.Command.declaration then return all.push (stx[1][1][0].getId)
      return all)
initialize
  let _ ← registerStatefulLinter (σ := Nat) (τ := Unit) 0
    (post := fun stx n _ prevs pres => do
      if stx.isOfKind ``Parser.Command.print then
        logInfoAt stx m!"{prevs names} before it; {pres names} arguments; {n} of them asked"
        return n + 1
      return n)
-- lsp-edits: first version
import OneAsksAnother
theorem a : 1 = 1 := rfl
#print a
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#print axioms c
theorem d : b = b := rfl
-- lsp-edits: next version
import OneAsksAnother
theorem a : 1 = 1 := by rfl
#print a
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#print axioms c
theorem d : b = b := rfl
-- lsp-edits: next version
import OneAsksAnother
theorem a : 1 = 1 := by rfl
#print a
theorem b' : 2 = 2 := rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#print axioms c
theorem d : b = b := rfl
-- lsp-edits: next version
import OneAsksAnother
theorem a : 1 = 1 := by rfl
theorem b' : 2 = 2 := rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#print axioms c
theorem d : b = b := rfl
#print d
