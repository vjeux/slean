/-!
spec 023 FR129: `try?`, run on each `sorry` of a proof once its command is done, makes its variables under names that the command hasn't
given. Under the ones that the goal has it came to the limit of recursion at another place here. (`main`'s file has a second
function, `bar`. In stock Lean 4.35.0 `try?` comes to that limit on its first `sorry`, whatever the limit is, and ends in an error there.)
-/
set_option autoTry.onSorry true
set_option pp.proofs true
theorem demo (distance : Nat) (idx : Nat) (a : Fin distance) (fuel : Nat) :
    a = if hidx : idx < distance then Fin.mk idx hidx else a := by
  have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; cases fuel
  · sorry
  next fuel =>
    split
    · rw [demo distance idx a fuel]
      sorry
    · rfl
termination_by fuel
decreasing_by sorry
