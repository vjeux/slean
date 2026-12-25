module
import Lean.Data.RArray
import all Lean.Data.RArray
open Lean

/-! spec 002 FR35: a range is split at its middle whatever its bounds are. slean up to 1.12.0 cut the bounds of
`RArray.ofFn.go` to machine words, and a range of two numbers that ends at 2^64 was one of a single number. -/

def parts (a : RArray Nat) : Nat := match a with | .leaf _ => 1 | .branch _ _ _ => 2
def value : Nat := parts (RArray.ofFn.go (n := 2 ^ 64) (fun i => i.val) (2 ^ 64 - 2) (2 ^ 64) (by decide) (by decide))
theorem less : value < 2 := by native_decide
theorem is : value = 2 := by unfold value RArray.ofFn.go; rfl
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
