-- lsp-edits: module TellsProofs
-- spec 043 FR43: a theorem behind `in` keeps its first part as well, and goes by what that had asked for. Those that another command elaborates (`inside`, `#guard_msgs`) get nothing of the version before, and begin anew.
import Lean
open Lean Elab Meta
elab "says_proof_of " x:ident : tactic => do
  let c ← getConstInfo x.getId
  logInfo m!"{x.getId} is proved by {c.value! (allowOpaque := true)}"
/-- A command that elaborates another one, which gets nothing of the version before. -/
elab "inside " c:command : command => Command.elabCommand c
-- lsp-edits: first version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
set_option linter.all false in
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  rfl
inside theorem b : 2 = 2 := by
  says_proof_of lem
  skip
  rfl
#guard_msgs(drop info) in
theorem c : 2 = 2 := by
  says_proof_of lem
  skip
  rfl
theorem d : True := trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
set_option linter.all false in
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  exact rfl
inside theorem b : 2 = 2 := by
  says_proof_of lem
  skip
  exact rfl
#guard_msgs(drop info) in
theorem c : 2 = 2 := by
  says_proof_of lem
  skip
  exact rfl
theorem d : True := trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
set_option linter.all false in
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  exact rfl
inside theorem b : 2 = 2 := by
  says_proof_of lem
  skip
  exact rfl
#guard_msgs(drop info) in
theorem c : 2 = 2 := by
  says_proof_of lem
  skip
  exact rfl
theorem d : True := trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
set_option linter.all false in
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  exact (rfl)
inside theorem b : 2 = 2 := by
  says_proof_of lem
  skip
  exact (rfl)
#guard_msgs(drop info) in
theorem c : 2 = 2 := by
  says_proof_of lem
  skip
  exact (rfl)
theorem d : True := trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
set_option linter.all false in
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  exact (rfl)
inside theorem b : 2 = 2 := by
  says_proof_of lem
  skip
  exact (rfl)
#guard_msgs(drop info) in
theorem c : 2 = 2 := by
  says_proof_of lem
  skip
  exact (rfl)
theorem d : True := trivial
