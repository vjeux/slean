import TasksAsLeans.EndWhole

/-! # The lists of an end, cut before the first `sync` task, and the entry that it hands in -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

theorem span_go {α : Type} (p : α → Bool) : ∀ (l acc : List α), ∃ a b, List.span.loop p l acc = (acc.reverse ++ a, b) ∧ l = a ++ b ∧ (∀ u ∈ a, p u = true) ∧
    (∀ u q, b = u :: q → p u = false)
  | [], acc => ⟨[], [], by simp [List.span.loop], rfl, by simp, by simp⟩
  | u :: l, acc => by
    unfold List.span.loop
    cases hp : p u with
    | true =>
      obtain ⟨a, b, h1, h2, h3, h4⟩ := span_go p l (u :: acc)
      exact ⟨u :: a, b, by simp only [h1]; simp, by simp [h2], fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ hp) (h3 w), h4⟩
    | false => exact ⟨[], u :: l, by simp, rfl, by simp, fun w q e => by cases e; exact hp⟩

/-- A list is cut before the first that isn't so. -/
theorem span_is {α : Type} (p : α → Bool) (l : List α) : ∃ a b, l.span p = (a, b) ∧ l = a ++ b ∧ (∀ u ∈ a, p u = true) ∧ (∀ u q, b = u :: q → p u = false) := by
  obtain ⟨a, b, h1, h⟩ := span_go p l []
  exact ⟨a, b, by unfold List.span; rw [h1]; rfl, h⟩

theorem through1_none (l : List Tid) (ls : List (List Tid)) (h : ∀ u ∈ l, s.isSync u = false) : Line.through1 s (l :: ls) = true := by
  simp only [Line.through1, List.all_eq_true]
  intro u hu; simp [h u hu]

/-- What the end hands in: nothing if there's nothing to do for others. -/
def endEntry (l : List Tid) (se : Bool) : List Entry := if l.isEmpty && !se then [] else [{ free := l, settle := se }]

theorem endEntry_settle (l : List Tid) (se : Bool) : ((endEntry l se).filter (·.settle)).length = se.toNat ∧ ((endEntry l se).filter (·.waits)).length = 0 ∧
    ((endEntry l se).map (·.places)).sum = 0 := by
  unfold endEntry
  cases se <;> cases h : l.isEmpty <;> simp

end Tasks.LSt
