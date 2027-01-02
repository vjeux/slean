-- lsp-edits: module SetsWhatIsHandedOn
-- spec 043 FR21, FR39: a program can look at what the stateful linters hand on, which the command's state has, and put something else there.
import Lean
open Lean Elab Command
initialize counts : StatefulLinter Nat Unit ←
  registerStatefulLinter (σ := Nat) (τ := Unit) 0 (post := fun stx n _ _ _ => do
    if stx.isOfKind ``Parser.Command.check then logInfoAt stx m!"{n} by now"
    return if stx.isOfKind ``Parser.Command.declaration then n + 1 else n)
elab "asks_them" : command => do
  let some its := (← get).prevLinterStates | logInfo "none yet"
  logInfo m!"{counts.prevState its.get} above"
elab "takes_them_back" : command => modify fun s => { s with prevLinterStates := none }
-- lsp-edits: first version
import SetsWhatIsHandedOn
theorem a : 1 = 1 := rfl
theorem b : 2 = 2 := rfl
asks_them
theorem c : 3 = 3 := rfl
#check c
takes_them_back
theorem d : 3 = 3 := rfl
#check d
-- lsp-edits: next version
import SetsWhatIsHandedOn
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
asks_them
theorem c : 3 = 3 := rfl
#check c
takes_them_back
theorem d : 3 = 3 := rfl
#check d
-- lsp-edits: next version
import SetsWhatIsHandedOn
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
asks_them
theorem c : 3 = 3 := rfl
#check c
takes_them_back
theorem d : 3 = 3 := rfl
#check d
-- lsp-edits: next version
import SetsWhatIsHandedOn
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
asks_them
theorem c : 3 = 3 := rfl
#check c
theorem d : 3 = 3 := rfl
#check d
-- lsp-edits: next version
import SetsWhatIsHandedOn
asks_them
theorem a_too : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
asks_them
theorem c : 3 = 3 := rfl
#check c
takes_them_back
theorem d : 3 = 3 := rfl
#check d
