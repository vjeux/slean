import TasksAsLeans.Ret

/-! # The lists on top of a thread, that are left to be handed on, and what's below them -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place}

/-- What the thread's frames are once the lists on top are taken off. -/
theorem left_is : ∀ (fs : List (LFr L)), fs = (Line.left fs).1.map .hands ++ (Line.left fs).2 ∧ (∀ q gs, (Line.left fs).2 ≠ .hands q :: gs)
  | [] => ⟨rfl, fun _ _ => by simp [Line.left]⟩
  | .hands q :: fs => by
    have ⟨a, b⟩ := left_is fs
    simp only [Line.left]
    exact ⟨by rw [List.map_cons, List.cons_append, ← a], b⟩
  | .runs _ _ :: _ | .looked _ _ _ :: _ | .adds _ _ :: _ | .starts _ :: _ => ⟨rfl, fun _ _ => by simp [Line.left]⟩

theorem Stack.left {T : Table L V} {i : Thr} : ∀ {fs : List (LFr L)}, Stack T i fs → Stack T i (Line.left fs).2
  | [], h => h
  | .hands _ :: fs, h => by
    have h' : Stack T i fs := h
    simp only [Line.left]; exact Stack.left h'
  | .runs _ _ :: _, h | .looked _ _ _ :: _, h | .adds _ _ :: _, h | .starts _ :: _, h => h

/-- A thread goes on with less than it was at. -/
theorem calm_running {T : Table L V} {fs : List (LFr L)} (h : ∀ f ∈ fs, f.calm = true) : Begun T fs ↔ ∀ u ∈ running fs, ∃ x, T u = some x ∧ x.code = none := by
  cases fs with
  | nil => exact Iff.rfl
  | cons f fs => cases f with
    | adds _ _ | starts _ => have := h _ (List.mem_cons_self ..); cases this
    | _ => exact Iff.rfl

theorem left_running : ∀ (fs : List (LFr L)), running (Line.left fs).2 = running fs
  | [] => rfl
  | .hands _ :: fs => by simp only [Line.left, running]; exact left_running fs
  | .runs _ _ :: _ | .looked _ _ _ :: _ | .adds _ _ :: _ | .starts _ :: _ => rfl

theorem left_leftOver : ∀ (fs : List (LFr L)), leftOver fs = (Line.left fs).1.flatten ++ leftOver (Line.left fs).2
  | [] => rfl
  | .hands q :: fs => by simp only [Line.left, leftOver, List.flatten_cons, left_leftOver fs, List.append_assoc]
  | .runs _ _ :: _ | .looked _ _ _ :: _ | .adds _ _ :: _ | .starts _ :: _ => rfl

theorem left_calm {fs : List (LFr L)} (h : ∀ f ∈ fs, f.calm = true) : ∀ f ∈ (Line.left fs).2, f.calm = true := fun f hf => by
  have ⟨a, _⟩ := left_is fs
  exact h f (by rw [a]; exact List.mem_append_right _ hf)

end Tasks.LSt
