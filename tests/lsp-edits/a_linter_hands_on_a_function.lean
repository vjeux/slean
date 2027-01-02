-- lsp-edits: module HandsAFunctionOn
-- spec 043 FR21, FR39: a stateful linter hands on a function, which no file can have as it is: nothing below the first command that gets one is given back to a build. (The editor still has it.)
import Lean
open Lean Elab Command
structure Says where
  f : Nat → Nat := id
initialize
  let _ ← registerStatefulLinter (σ := Says) (τ := Unit) {} (post := fun stx says _ _ _ => do
    if stx.isOfKind ``Parser.Command.declaration then return { f := fun n => says.f n + 1 }
    if stx.isOfKind ``Parser.Command.check then logInfoAt stx m!"{says.f 0}"
    return says)
-- lsp-edits: first version
import HandsAFunctionOn
#check 1
theorem a : 1 = 1 := rfl
theorem b : 2 = 2 := rfl
#check 2
theorem c : a = a := rfl
#check 3
-- lsp-edits: next version
import HandsAFunctionOn
#check 1
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
#check 2
theorem c : a = a := rfl
#check 3
-- lsp-edits: next version
import HandsAFunctionOn
#check 1
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
#check 2
theorem c : a = a := rfl
#check 3
-- lsp-edits: next version
import HandsAFunctionOn
#check 1
#check 2
theorem c : 1 = 1 := rfl
#check 3
