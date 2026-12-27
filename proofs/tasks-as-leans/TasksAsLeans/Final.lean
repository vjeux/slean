import TasksAsLeans.Give

/-! # What an end needs, from the invariant -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- What `t`'s end needs: `t` runs on the thread `i`, whose frames are `fs0`; it goes on with `fs`, as a worker or not. -/
structure Ending (s : LSt M L V) (i : Thr) (t : Tid) (x : Task L V) (h0 : LTh L) (loc : Tid → Option Place) : Prop where
  task : s.tasks t = some x
  noVal : x.val = none
  noCode : x.code = none
  place : loc t = some (.runs i) ∨ (loc t = none ∧ x.promise = true)
  thread : s.threads i = some h0
  waits : h0.waits = none
  lends : h0.lends = false

theorem Ending.notHas {i : Thr} {t : Tid} {x : Task L V} {h0 : LTh L} (g : s.GoodAt P [] loc) (e : Ending s i t x h0 loc) : ¬ s.Has t := fun h => by
  rcases g.has_loc h with ⟨p, h⟩ | h <;> rcases e.place with q | ⟨q, _⟩ <;> rw [q] at h <;> cases h

end Tasks.LSt
