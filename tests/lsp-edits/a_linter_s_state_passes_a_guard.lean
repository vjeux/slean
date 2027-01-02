-- lsp-edits: module PassesAGuard
-- spec 043 FR21, FR39: no linter runs for a command with `#guard_msgs`, but for the one in it, whose own are a step of it: what the stateful ones hand on goes by it, or comes out of it. And a command whose parser said an error has the stateful ones
-- all the same, without the others.
import Lean
open Lean Elab Command
initialize
  let _ ← registerStatefulLinter (σ := Nat) (τ := Unit) 0 (post := fun stx n _ _ _ => do
    if stx.isOfKind ``Parser.Command.check then logInfoAt stx m!"{n} by now"
    return if stx.isOfKind ``Parser.Command.declaration then n + 1 else n)
-- lsp-edits: first version
import PassesAGuard
theorem a : 1 = 1 := rfl
#guard_msgs(drop all) in
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#check c
/-- info: 1 : Nat -/
#guard_msgs in
#check 1
theorem d : b = b := rfl
#check d
-- lsp-edits: next version
import PassesAGuard
theorem a : 1 = 1 := by rfl
#guard_msgs(drop all) in
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#check c
/-- info: 1 : Nat -/
#guard_msgs in
#check 1
theorem d : b = b := rfl
#check d
-- lsp-edits: next version
import PassesAGuard
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
#guard_msgs(drop all) in
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#check c
/-- info: 1 : Nat -/
#guard_msgs in
#check 1
theorem d : b = b := rfl
#check d
-- lsp-edits: next version
import PassesAGuard
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by
#guard_msgs(drop all) in
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#check c
/-- info: 1 : Nat -/
#guard_msgs in
#check 1
theorem d : b = b := rfl
#check d
-- lsp-edits: next version
import PassesAGuard
theorem a : 1 = 1 := by rfl
theorem a_too 1 = 1 := by rfl
#guard_msgs(drop all) in
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
#check c
/-- info: 1 : Nat -/
#guard_msgs in
#check 1
theorem d : b = b := rfl
#check d
