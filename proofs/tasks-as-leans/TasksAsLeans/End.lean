import TasksAsLeans.Comm

/-! # What an end does to the tasks: the value is stored, and those that waited for it are canceled with it -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V}

/-- What the end of `t`, which is `x`, does to the tasks. -/
def endTasks (t : Tid) (x : Task L V) (v : V) : Tid → Option (Task L V) → Option (Task L V) := fun d y =>
  let y := if d = t then some { x with val := some v, deps := [], code := none } else y
  if x.canceled && x.deps.contains d then y.map fun y => { y with canceled := true } else y

theorem stores_tasks {s : LSt M L V} {t : Tid} {x : Task L V} (hx : s.tasks t = some x) (v : V) :
    s.stores t v = { s with tasks := fun d => endTasks t x v d (s.tasks d) } := by
  unfold stores
  simp only [hx]
  cases hc : x.canceled
  · simp only [Bool.false_eq_true, ↓reduceIte, setTask, endTasks, hc, Bool.false_and]
    congr 1
  · simp only [↓reduceIte, setTask, endTasks, hc, Bool.true_and]
    congr 1; funext d
    simp only [upd]
    cases hd : x.deps.contains d <;> by_cases e : d = t <;> simp [e] <;> cases s.tasks d <;> simp_all

end Tasks.LSt
