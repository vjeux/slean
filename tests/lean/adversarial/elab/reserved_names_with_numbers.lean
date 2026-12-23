import Lean
/-!
spec 023 FR110: the names Lean reserves for the theorems it makes on demand end in a number, which is read as
`String.toNat?` reads one: `_` between digits is part of a number, a leading zero is allowed, and a number past 64
bits is that number and no smaller one. A name Lean doesn't reserve is unknown.
-/

-- `hcongr_<n>`: for a function of `n` arguments
#check Nat.add.hcongr_2
#check Nat.add.hcongr_0_2
#check Nat.add.hcongr_02
#check Nat.add.hcongr_1_0
#check Nat.add.hcongr_18446744073709551616
#check Nat.add.hcongr_18446744073709551618
#check Nat.add.hcongr_0
#check Nat.add.hcongr_
#check Nat.add.hcongr__2
#check Nat.add.hcongr_2_
#check Nat.add.hcongr_2__2
-- `eq_<n>`: the equations of a definition
#check Nat.add.eq_1
#check Nat.add.eq_0_1
#check Nat.add.eq_01
#check Nat.add.eq_18446744073709551617
#check Nat.add.eq_def

def f (a : Nat) (_ : a = a) (b : Nat) : Nat := a + b
#check f.hcongr_3
#check f.hcongr_18446744073709551619
#check f.eq_1
#check f.eq_4294967297

open Lean Meta in
run_meta
  for n in [`Nat.add.hcongr_0_2, `Nat.add.hcongr_18446744073709551618, `Nat.add.eq_18446744073709551617, `Nat.add.congr_simp, `f.eq_01] do
    let there ← try let _ ← realizeGlobalConstNoOverloadCore n; pure "there" catch _ => pure "unknown"
    logInfo m!"{n}: {there}, reserved {isReservedName (← getEnv) n}"

-- (the third argument's two sides are the same terms only up to the proof between them)
theorem same (a : Nat) (h h' : a = a) (b b' : Nat) (e : b = b') : f a h b ≍ f a h' b' := by
  exact f.hcongr_3 a a rfl h h' (proof_irrel_heq h h') b b' e
