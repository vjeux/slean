-- lsp-edits: module Gate
-- spec 043 FR39, FR42: a proof waits for a promise that a command below resolves. That one gets its turn, since a theorem's proof runs beside the commands below it, in official Lean as well. Whoever
-- compares what the commands above it left waits for their proofs: this one's would never end.
import Lean
open Lean Elab Command Tactic
initialize gate : IO.Ref (Option (IO.Promise Unit)) ← IO.mkRef none
elab "puts_up_a_gate" : command => do gate.set (some (← IO.Promise.new))
elab "waits_at_the_gate" : tactic => do
  if let some p ← gate.get then discard <| IO.wait p.result?
elab "opens_the_gate" : command => do
  if let some p ← gate.get then p.resolve ()
  logInfo "open"
-- lsp-edits: first version
import Gate
puts_up_a_gate
theorem edited : 1 = 1 := by rfl
theorem waits : True := by waits_at_the_gate; trivial
theorem between : 2 = 2 := rfl
theorem between' : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
#print axioms waits
-- lsp-edits: next version
import Gate
puts_up_a_gate
theorem edited : 1 = 1 := by decide
theorem waits : True := by waits_at_the_gate; trivial
theorem between : 2 = 2 := rfl
theorem between' : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
#print axioms waits
-- lsp-edits: next version
import Gate
puts_up_a_gate
theorem edited : 1 = 1 := by decide
theorem waits : True := by waits_at_the_gate; exact True.intro
theorem between : 2 = 2 := rfl
theorem between' : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
#print axioms waits
-- lsp-edits: next version
import Gate
puts_up_a_gate
theorem edited : 1 = 1 := by decide
theorem waits : True := by waits_at_the_gate; exact True.intro
theorem between : 2 = 2 := by rfl
theorem between' : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
#print axioms waits
