-- lsp-edits: module TellsProofs
-- spec 043 FR43: where a proof is edited, Lean keeps the theorem's statement from the version before. What that went by counts all the same: the statement is another one once the proof of `lem` is, and the commands below see it.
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
-- lsp-edits: first version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : by_proof_of lem := by
  skip
  rfl
#check a
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : by_proof_of lem := by
  skip
  exact rfl
#check a
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
theorem a : by_proof_of lem := by
  skip
  exact rfl
#check a
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
theorem a : by_proof_of lem := by
  skip
  exact (rfl)
#check a
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : by_proof_of lem := by
  skip
  exact (rfl)
#check a
theorem b : True := by
  trivial
