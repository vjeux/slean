-- lsp-edits: first version
-- Lean's own linter of unused variables asks a function of the file whether one is to be ignored. It looks at what the command says of its terms, for which a command that's given back has to run.
import Lean
open Lean Linter
@[unused_variables_ignore_fn]
def ignores : IgnoreFunction := fun _ _ _ => true
theorem a (h : 1 = 1) : True := trivial
theorem b (n : Nat) (h : 2 = 2) : True := by
  have k := h
  trivial
-- lsp-edits: next version
import Lean
open Lean Linter
@[unused_variables_ignore_fn]
def ignores : IgnoreFunction := fun _ _ _ => false
theorem a (h : 1 = 1) : True := trivial
theorem b (n : Nat) (h : 2 = 2) : True := by
  have k := h
  trivial
-- lsp-edits: next version
import Lean
open Lean Linter
def ignores : IgnoreFunction := fun _ _ _ => false
theorem a (h : 1 = 1) : True := trivial
theorem b (n : Nat) (h : 2 = 2) : True := by
  have k := h
  trivial
