-- lsp-edits: module WhetherOnly
-- `f.eq_1` is there for the file's own branch only since the second command has it worked out; the first one had it worked out on a proof's branch.
import Lean
open Lean Elab Command
elab "whether " x:ident : command => do
  logInfo m!"{(← getEnv).findAsync? x.getId |>.isSome}"
elab "whether " x:ident n:ident : command => do
  let is := (← getEnv).findAsync? x.getId |>.isSome
  elabCommand (← `(theorem $n : $(quote is) = $(quote is) := rfl))
-- lsp-edits: first version
import WhetherOnly
def f (n : Nat) : Nat := n + 1
theorem t1 : f 1 = 2 := by simp only [f]
theorem mid : True := trivial
attribute [simp] f
theorem mid2 : True := trivial
whether f.eq_1 one
whether f.eq_1
#print one
-- lsp-edits: next version
import WhetherOnly
def f (n : Nat) : Nat := n + 1
theorem t1 : f 1 = 2 := rfl
theorem mid : True := trivial
theorem no_attribute : True := trivial
theorem mid2 : True := trivial
whether f.eq_1 one
whether f.eq_1
#print one
