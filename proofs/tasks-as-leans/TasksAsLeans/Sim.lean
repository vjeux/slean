import TasksAsLeans.Line

/-!
# How the line's manager is one of official Lean's runs

The idea: official Lean makes the whole hold of an end in the moment in which slean stores the value and hands the end in. So its state is at all times
what slean's would be with the line worked off, `LSt.locked`, but for the threads' numbers. To work the line off is then no step of official Lean's, and
a step that takes the lock begins in the state that official Lean is in.
-/

namespace Tasks.LSt
variable {M L V : Type}

/-- (Lean's library calls these two something else in each version.) -/
theorem ite_yes {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_no {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

theorem begins_line {s s' : LSt M L V} {t : Tid} {l : L} (h : s.begins t = some (s', l)) : s'.line = s.line := by
  simp only [begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, _, ⟨f, c⟩, _, h⟩ := h
  cases h; rfl

theorem one_line (s : LSt M L V) (new : Bool) (most : Nat) : (s.one new most).line = s.line := by
  unfold one; split <;> rfl

theorem hand_line (s : LSt M L V) (new : Bool) (t : Tid) {late : Bool} : (s.hand new t late).line = s.line := by
  unfold hand
  split
  · rfl
  · split
    · rfl
    · split
      · exact one_line ..
      · split <;> rfl
      · rfl

theorem hands_line (new : Bool) {late : Bool} : ∀ (ts : List Tid) (s : LSt M L V), (ts.foldl (fun s t => s.hand new t late) s).line = s.line
  | [], _ => rfl
  | t :: ts, s => (hands_line new ts (s.hand new t late)).trans (hand_line s new t)

theorem first_line {s s' : LSt M L V} {t : Tid} (h : s.first = some (t, s')) : s'.line = s.line := by
  unfold first at h
  obtain ⟨p, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · cases h; rfl

/-- Whoever leaves for good only counts no more. -/
theorem allLeave_is (s : LSt M L V) : ∃ n, s.allLeave = { s with made := n } := by
  unfold allLeave; split
  · exact ⟨_, rfl⟩
  · exact ⟨s.made, rfl⟩
theorem allLeave_line (s : LSt M L V) : s.allLeave.line = s.line := by obtain ⟨n, h⟩ := allLeave_is s; rw [h]
theorem allLeave_tasks (s : LSt M L V) : s.allLeave.tasks = s.tasks := by obtain ⟨n, h⟩ := allLeave_is s; rw [h]
theorem allLeave_threads (s : LSt M L V) : s.allLeave.threads = s.threads := by obtain ⟨n, h⟩ := allLeave_is s; rw [h]
theorem allLeave_queue (s : LSt M L V) : s.allLeave.queue = s.queue := by obtain ⟨n, h⟩ := allLeave_is s; rw [h]
theorem allLeave_back (s : LSt M L V) : s.allLeave.back = s.back := by obtain ⟨n, h⟩ := allLeave_is s; rw [h]
theorem allLeave_shut (s : LSt M L V) : s.allLeave.shut = s.shut ∧ s.allLeave.max = s.max ∧ s.allLeave.nextTask = s.nextTask := by obtain ⟨n, h⟩ := allLeave_is s; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem starts_go_line : ∀ (n : Nat) (s : LSt M L V), (starts.go n s).line = s.line
  | 0, s => allLeave_line s
  | n + 1, s => by
    unfold starts.go
    split
    · rfl
    · split
      · exact allLeave_line s
      · next h =>
        split
        · exact (starts_go_line n _).trans (first_line h)
        · split
          · next h' => exact (starts_go_line n _).trans ((begins_line h').trans (first_line h))
          · exact first_line h

theorem starts_line (s : LSt M L V) : s.starts.line = s.line := by
  unfold starts; exact starts_go_line ..

theorem spare_line (s : LSt M L V) (new : Bool) (e : Entry) : (s.spare new e).line = s.line := by
  unfold spare one; split
  · split <;> rfl
  · rfl

theorem spare_threads (s : LSt M L V) (new : Bool) (e : Entry) : (s.spare new e).threads = s.threads := by
  unfold spare one; split
  · split <;> rfl
  · rfl

theorem works1_line (s : LSt M L V) (e : Entry) : (s.works1 e).line = s.line := by
  unfold works1
  exact (starts_line _).trans ((hands_line ..).trans (spare_line ..))

theorem go_line : ∀ (es : List Entry) (s : LSt M L V), (locked.go es s).line = if es.isEmpty then s.line else []
  | [], _ => rfl
  | [e], s => by simp only [locked.go]; exact works1_line ..
  | e :: e' :: es, s => by
    show (locked.go (e' :: es) _).line = _
    rw [go_line (e' :: es)]; rfl

/-- Once the lock is taken nothing is in the line. -/
theorem locked_line (s : LSt M L V) : s.locked.line = [] := by
  unfold locked; rw [go_line]; split
  · next h => exact List.isEmpty_iff.mp h
  · rfl

end Tasks.LSt

