/-!
spec 023 FR129: `try?`, run on each `sorry` of a proof once its command is done, makes its variables under names that the command hasn't
given. Under the ones that the goal has it came to the limit of recursion at another place here.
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

structure Ev (p : Prop) : Type where
  isTrue : p

def bar (distance : Nat) (idx : Nat) (a : Fin distance) (fuel : Nat) :
    Ev (a = if hidx : idx < distance then Fin.mk idx hidx else a) := by
  have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; have _ := 0; cases fuel
  · sorry
  next fuel =>
    split
    · rw [(bar distance idx a fuel).isTrue]
      sorry
    · apply Ev.mk
      rfl
termination_by fuel
decreasing_by sorry
