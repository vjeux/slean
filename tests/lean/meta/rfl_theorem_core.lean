import Lean
open Lean Meta

/-! `isRflTheoremCore` (SimpTheorems.lean:209) without `backward.dsimp.useDefEqAttr`: the
theorem's body is inspected (isRflProofCore), against Lean: rfl theorems (by `rfl`, `Eq.refl`,
under binders, through `Eq.symm`), a non-rfl theorem, a non-theorem, and dsimp using them. -/

theorem t1 : (fun x : Nat => x) 3 = 3 := rfl
theorem t2 (n : Nat) : n + 0 = n := Eq.refl n
theorem t3 (n : Nat) : n = n + 0 := Eq.symm (t2 n)
theorem t4 (n : Nat) : 0 + n = n := Nat.zero_add n
def d1 : Nat := 1

set_option backward.dsimp.useDefEqAttr false in
#eval show MetaM Unit from do
  for n in [``t1, ``t2, ``t3, ``t4, ``d1] do
    IO.println s!"{n}: {← isRflTheorem n} {← isBackwardRflTheorem n}"

set_option backward.dsimp.useDefEqAttr false in
example (n : Nat) : n + 0 + 0 = n := by dsimp only [t2]
