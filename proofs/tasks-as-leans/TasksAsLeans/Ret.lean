import TasksAsLeans.Rest
import TasksAsLeans.Calm

/-! # The tasks after an end are those before it, later on -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {S : LSt M L V} {loc : Tid → Option Place}

/-- The table after the end is the one before it later on, and `t` has a value now. -/
theorem endTasks_later {t : Tid} {x : Task L V} (hx : S.tasks t = some x) (hc : x.code = none) (v : V) :
    TLater S.tasks (fun d => endTasks t x v d (S.tasks d)) none := fun u y hy => by
  by_cases e : u = t
  · subst e; rw [hx] at hy; cases hy
    refine ⟨if x.canceled && x.deps.contains u then { x with val := some v, deps := [], code := none, canceled := true } else { x with val := some v, deps := [], code := none }, ?_, ?_, ?_, fun _ => ?_⟩
    · simp only [endTasks, ↓reduceIte]; split <;> rfl
    · split <;> rfl
    · split <;> exact fun _ => rfl
    · split <;> exact ⟨rfl, fun _ => rfl, .inr ⟨hc.symm, id⟩⟩
  · refine ⟨if x.canceled && x.deps.contains u then { y with canceled := true } else y, ?_, ?_, ?_, fun _ => ?_⟩
    · simp only [endTasks, e, ↓reduceIte, hy]; split <;> rfl
    · split <;> rfl
    · split <;> exact id
    · split <;> exact ⟨rfl, id, .inr ⟨rfl, id⟩⟩

/-- What the thread `i` goes on with is part of what it was at. -/
theorem Stack.tail {T : Table L V} {i : Thr} {f : LFr L} {fs : List (LFr L)} (g : Stack T i (f :: fs)) : Stack T i fs := by
  cases f with
  | runs c _ => cases c with
    | none => obtain ⟨rfl, _⟩ := g; trivial
    | some _ => exact g.2
  | looked _ _ _ | adds _ _ => exact g.2
  | starts _ => obtain ⟨rfl, _⟩ := g; trivial
  | hands _ => exact g

end Tasks.LSt
