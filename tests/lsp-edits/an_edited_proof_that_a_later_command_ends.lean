-- lsp-edits: module ProofWaits
-- spec 043 FR12: the edited proof itself waits for a promise that a command below it resolves, by a command that ran again above it.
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
import ProofWaits
puts_up_a_gate
theorem waits : True := by waits_at_the_gate; trivial
theorem between : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofWaits
puts_up_a_gate /- a new one -/
theorem waits : True := by waits_at_the_gate; exact trivial
theorem between : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
