import TasksAsLeans.Lists

/-! # Official Lean's state once an end has stored its value -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V}

/-- The tasks after an end, as official Lean's `stores` leaves them. -/
theorem stores_raw {t : Tid} {x : Task L V} (hx : s.tasks t = some x) (v : V) (k : Nat) (o : Option Holder) :
    (s.raw P k o).stores t v = ({ s.raw P k o with tasks := fun d => endTasks t x v d (s.tasks d) }, x.deps) := by
  unfold State.stores
  rw [show (s.raw P k o).tasks t = some x from hx]
  cases hc : x.canceled
  · simp only [Bool.false_eq_true, ↓reduceIte, State.setTask, endTasks, hc, Bool.false_and]
    congr 2
  · simp only [↓reduceIte, State.setTask, endTasks, hc, Bool.true_and]
    congr 2; funext d
    show Option.map _ (upd s.tasks t _ d) = _
    simp only [upd]
    cases hd : x.deps.contains d <;> by_cases e : d = t <;> simp [e] <;> cases s.tasks d <;> simp_all

end Tasks.LSt
