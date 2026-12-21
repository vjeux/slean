import Lean

/-!
spec 023 FR95: reaching `maxRecDepth` is a runtime exception wherever the limit is checked: in
`grind`'s tactics, in a macro and in a command. `first`, `try` and `catch` don't take it for an
alternative's failure.
-/

open Lean Elab

-- `repeat` in `grind` is `first (tac; repeat tac) (skip)`.
example (a b : Nat) (h : a = b) : b = a := by
  grind => repeat skip

partial def forever : MacroM Syntax := do
  Macro.withIncRecDepth (← getRef) forever

macro "macro_loop" : tactic => return ⟨← forever⟩

example : True := by
  first | macro_loop | trivial

macro "term_loop" : term => return ⟨← forever⟩

elab "catch_term_loop" : term => do
  try Term.elabTerm (← `(term_loop)) none
  catch _ => return mkNatLit 0

#check catch_term_loop

syntax "command_loop" : command
macro_rules | `(command_loop) => `(command_loop)

command_loop

elab "catch_command_loop" : command => do
  try Command.elabCommand (← `(command_loop))
  catch ex => logInfo m!"caught {ex.toMessageData}, runtime: {ex.isRuntime}"

catch_command_loop
