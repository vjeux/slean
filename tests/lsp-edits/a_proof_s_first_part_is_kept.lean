-- lsp-edits: module TellsProofs
-- spec 043 FR43: where a proof is edited at its end, Lean keeps its first part from the version before, and nobody asks for anything there again. What that part went by counts all the same: also once the end was edited more than once, and once it was undone. Below an edit that is nothing to it the theorem is given back.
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
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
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
  skip
  exact (rfl)
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  exact Eq.refl 2
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := two
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  exact Eq.refl _
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  exact Eq.refl _
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  rfl
theorem b : True := by
  trivial
-- lsp-edits: next version
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem more : True := trivial
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  rfl
theorem b : True := by
  trivial
-- lsp-edits: next version, spliced 3, answered fast
import TellsProofs
theorem one : 2 + 1 = 3 := rfl
theorem two : 2 + 1 = 3 := rfl
theorem more : True := by trivial
theorem lem : 2 + 1 = 3 := one
theorem a : 2 = 2 := by
  says_proof_of lem
  skip
  rfl
theorem b : True := by
  trivial
