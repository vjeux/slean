import Lean
set_option Elab.async false
open Lean Meta

/-!
spec 001 FR3 (same proof terms), spec 004 FR9: `simp` on `have` telescopes
(`Lean.Meta.Simp.simpHaveTelescope`): unused declarations dropped (`zetaUnused`), fixed ones
(the body's type depends on them) only `dsimp`ed, the others simplified with `have_congr'` and its
variants. The proofs are printed whole, so a different telescope proof shows.
-/

theorem t1 (x : Nat) : (have a := x + 0; have b := 1; a + b) = x + 1 := by simp
theorem t2 (x : Nat) : (have a := x + 0; have _b := a * 2; a) = x := by simp
theorem t3 (f : Nat → Nat) (x : Nat) : (have a := f (x + 0); have b := a; b + 0) = f x := by simp
theorem t4 (p : Nat → Prop) (h : ∀ n, p n) : (have k := 2 + 3; p k) := by simp [h]
theorem t5 (x y : Nat) (h : y = x) : (have a := y; have b := a + 0; b) = x := by simp [h]

#eval show MetaM Unit from do
  for n in [``t1, ``t2, ``t3, ``t4, ``t5] do
    match ← getConstInfo n with
    | .thmInfo v => logInfo m!"{n}: {toString v.value}"
    | _ => logInfo "not a theorem"
