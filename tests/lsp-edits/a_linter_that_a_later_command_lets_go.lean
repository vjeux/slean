-- lsp-edits: module LinterWaits
-- spec 043 FR12: a linter of an edited command waits for a promise that a command below it resolves. Official Lean runs that one meanwhile.
import Lean
open Lean Elab Command
initialize gate : IO.Ref (Option (IO.Promise Unit)) ← IO.mkRef none
elab "puts_up_a_gate" : command => do gate.set (some (← IO.Promise.new))
elab "opens_the_gate" : command => do
  if let some p ← gate.get then p.resolve ()
  logInfo "open"
elab "marked " n:num : command => logInfo m!"marked {n}"
initialize addLinter {
  run := fun stx => do
    if stx[0].getAtomVal == "marked " || stx[0].getAtomVal == "marked" then
      if let some p ← gate.get then discard <| IO.wait p.result?
      logInfoAt stx "waited"
  name := `waits }
-- lsp-edits: first version
import LinterWaits
puts_up_a_gate
theorem first : 1 = 1 := rfl
marked 1
theorem between : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LinterWaits
puts_up_a_gate /- a new one -/
theorem first : 1 = 1 := by rfl
marked 1
theorem between : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LinterWaits
puts_up_a_gate /- another -/
theorem first : 1 = 1 := by rfl
marked 2
theorem between : 2 = 2 := rfl
opens_the_gate
theorem last : 3 = 3 := rfl
