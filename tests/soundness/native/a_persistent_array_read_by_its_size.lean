import Lean
open Lean Meta Grind.Arith.Cutsat

/-! spec 002 FR36: `PersistentArray.get!` finds an element by `tailOff` and never looks at `size`, and `reorderVarMap` asks it for
each of its numbers. slean asked `size` first: in an array of size 2 whose tail begins at 3, the element at 4 was the default for a
program and 2 for a proof. -/

def made : PersistentArray Nat := { root := .leaf #[], tail := #[4, 2], size := 2, shift := 0, tailOff := 3 }
def value : Nat := (reorderVarMap made #[4]).tail[0]!

theorem is : value = 2 := by
  have e : value = ((({} : PersistentArray Nat).push (made.get! 4)).tail)[0]! := by
    unfold value reorderVarMap; simp [Id.run]; rfl
  have g : made.get! 4 = 2 := by decide +kernel
  rw [e, g]
  unfold PersistentArray.push
  rcases System.Platform.numBits_eq with h | h <;> simp [PersistentArray.branching, PersistentArray.initShift, h]
theorem other : value = 0 := by native_decide
theorem no : False := by have h := other; rw [is] at h; exact absurd h (by decide)
#print axioms no
