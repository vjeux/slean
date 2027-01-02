-- lsp-edits: module TellsProofs
-- spec 043 FR43: the version whose first part is kept can be at work yet when the next one begins, or be cancelled: what it asked for counts as in any other.
import Lean
open Lean Elab Meta
/-- Says what a theorem above is proved by. -/
elab "says_proof_of " x:ident : tactic => do
  let c ← getConstInfo x.getId
  logInfo m!"{x.getId} is proved by {c.value! (allowOpaque := true)}"
/-- A statement that goes by what a theorem above is proved by. -/
elab "by_proof_of " x:ident : term => do
  let c ← getConstInfo x.getId
  let n := if (c.value! (allowOpaque := true)).isConstOf `one then 1 else 2
  mkEq (mkNatLit n) (mkNatLit n)
/-- Gives the next edit time to come. -/
elab "takes_a_while" : tactic => IO.sleep 100
-- lsp-edits: first version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  takes_a_while
  rfl
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  takes_a_while
  takes_a_while
  rfl
theorem b : True := by
  trivial
-- lsp-edits: next version, after 20 ms
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  takes_a_while
  takes_a_while
  exact rfl
theorem b : True := by
  trivial
-- lsp-edits: next version, after 150 ms
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  takes_a_while
  skip
  exact rfl
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
theorem a : 2 = 2 := by
  says_proof_of lem
  takes_a_while
  skip
  exact rfl
theorem b : True := by
  trivial
