import Lean
/-!
spec 027 FR27: `simp` tells of an exponent past `exponentiation.threshold` that it met, once in a declaration and where Lean does: also
where the run ends at the recursion's depth or by a simproc's exception, and before what a simproc says after it.
-/
open Lean Meta Elab
set_option linter.unusedSimpArgs false

variable (y : Fin (2 ^ 4294967296)) [OfNat (Fin (2 ^ 4294967296)) 2]

example (x : Nat) : x + 0 = x := by simp
-- a run that ends at the recursion's depth
example : (2 : Fin (2 ^ 4294967296)) = y := by simp
example : (2 : Fin (2 ^ 4294967296)) = y := by dsimp
example : (2 : Fin (2 ^ 4294967296)) = y := by first | simp | sorry
-- one that comes to its end
example (z : Nat) : 2 ^ 4294967296 = z := by simp
example (z : Nat) : 2 ^ 4294967296 + 0 = z ∧ 2 ^ 4294967297 = z := by simp

opaque g : Nat → Nat
/-- Says what it's given. -/
simproc_decl says (g _) := fun e => do
  logInfo m!"asked about {e}"
  return .continue
/-- Throws. -/
simproc_decl throws (g _) := fun e => do
  throwError "{e} isn't for it"
example (z : Nat) : 2 ^ 4294967296 = z ∧ g z = 3 := by simp [says]
example (z : Nat) : g z = 3 ∧ 2 ^ 4294967296 = z := by simp [says]
example (z : Nat) : 2 ^ 4294967296 = z ∧ g z = 3 := by simp [throws]
example (z : Nat) : g z = 3 ∧ 2 ^ 4294967296 = z := by simp [throws]
example (z : Nat) : 2 ^ 4294967296 = z ∧ g z = 3 ∧ (2 : Fin (2 ^ 4294967296)) = y := by simp [says]
