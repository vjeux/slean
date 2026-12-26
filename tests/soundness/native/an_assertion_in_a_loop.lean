import Lean
open Lean Meta Elab

/-! spec 023 FR109: an assertion of Lean's that fails inside a loop ends the loop, its state the empty one, and the function goes
on. slean up to 1.12.0 gave the whole function up, where a proof about it goes on. No number is large and nothing is private here:
parameter 5 of a function with three parameters is to be erased. -/

def x (i : Nat) : Expr := .fvar ⟨.num `x i⟩
def r := FixedParamPerms.erase { numFixed := 2, perms := #[#[some 0, some 1, none]], revDeps := #[#[#[], #[], #[]]] } #[x 0, x 1] #[#[5]]
theorem a : r.1.perms.size = 1 := by decide +kernel
theorem b : r.1.perms.size = 0 := by native_decide
theorem no : False := by have h := b; rw [a] at h; exact absurd h (by decide)
#print axioms no
