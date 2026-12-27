import TasksAsLeans.EndLine

/-! # What can start goes by the counts and the queue, and a new thread waits for nothing -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- What can start goes by the counts and the queue alone. -/
theorem Settled.tr {φ : Tid → Option (Task L V) → Option (Task L V)} {ψ : Thr → Option (LTh L) → Option (LTh L)} {m : M → M} {ext : List Entry} {δ β : Nat}
    (h : s.Settled) (h1 : (s.tr φ ψ m ext δ β).withTask = s.withTask) (h2 : (s.tr φ ψ m ext δ β).busy = s.busy + (ext.map (·.places)).sum) : (s.tr φ ψ m ext δ β).Settled := by
  rcases h with h | h | h
  · left; unfold LSt.idle at *; rw [h1]; exact h
  · right; left; rw [tr_room h2]; exact h
  · right; right; refine ⟨?_, h.2⟩; rw [tr_first, h.1]; rfl

/-! A thread that's there only since the line was worked off waits for nothing. -/

theorem new_hand : ∀ (late new : Bool) (ts : List Tid) {s : LSt M L V} {j : Thr} {h : LTh L}, (∀ y, s.threads j = some y → y.waits = none ∧ y.told = false) →
    (ts.foldl (fun s t => s.hand new t late) s).threads j = some h → h.waits = none ∧ h.told = false := fun late new ts => by
  induction ts with
  | nil => exact fun a b => a _ b
  | cons t ts ih =>
    intro s j h a b
    refine ih (s := s.hand new t late) (fun y hy => ?_) b
    unfold LSt.hand at hy
    split at hy
    · exact a y hy
    · split at hy
      · exact a y hy
      · split at hy
        · refine a y ?_
          have : (s.one new (s.max + s.lent)).threads = s.threads := by unfold LSt.one; split <;> rfl
          exact this ▸ hy
        · split at hy
          · simp only [LSt.ownThread, upd] at hy
            split at hy
            · cases hy; exact ⟨rfl, rfl⟩
            · exact a y hy
          · exact a y hy
        · exact a y hy

theorem new_start : ∀ (n : Nat) {s : LSt M L V} {j : Thr} {h : LTh L}, (∀ y, s.threads j = some y → y.waits = none ∧ y.told = false) →
    (starts.go n s).threads j = some h → h.waits = none ∧ h.told = false := fun n => by
  induction n with
  | zero => exact fun {s} j h a b => a h (by rw [← allLeave_threads s]; exact b)
  | succ n ih =>
    intro s j h a b
    unfold starts.go at b
    split at b
    · exact a h b
    · cases hf : s.first with
      | none => rw [hf] at b; exact a h (by rw [← allLeave_threads s]; exact b)
      | some q =>
        obtain ⟨t, s1⟩ := q
        rw [hf] at b
        have a1 : ∀ y, s1.threads j = some y → y.waits = none ∧ y.told = false := fun y hy => a y ((first_rest hf).1 ▸ hy)
        dsimp only at b
        split at b
        · exact ih a1 b
        · cases hb' : s1.begins t with
          | none => rw [hb'] at b; exact a1 h b
          | some q =>
            rw [hb'] at b
            refine ih (fun y hy => ?_) b
            simp only [LSt.add, upd] at hy
            split at hy
            · cases hy; exact ⟨rfl, rfl⟩
            · exact a1 y ((begins_threads hb').1 ▸ hy)

theorem new_works1 (e : Entry) {s : LSt M L V} {j : Thr} {h : LTh L} (a : ∀ y, s.threads j = some y → y.waits = none ∧ y.told = false)
    (hy : (s.works1 e).threads j = some h) : h.waits = none ∧ h.told = false := by
  rw [works1_any] at hy
  exact new_start _ (fun z hz => new_hand _ _ _ (s := s.spare (s.none_ e.settle) e) (fun q hq => a q (by rw [spare_threads] at hq; exact hq)) hz) hy

theorem GoodAt.newThread : ∀ (es : List Entry) {s : LSt M L V} {j : Thr} {h : LTh L},
    s.threads j = none → (locked.go es s).threads j = some h → h.waits = none ∧ h.told = false := by
  have all : ∀ (es : List Entry) {s : LSt M L V} {j : Thr} {h : LTh L}, (∀ y, s.threads j = some y → y.waits = none ∧ y.told = false) →
      (locked.go es s).threads j = some h → h.waits = none ∧ h.told = false := fun es => by
    induction es with
    | nil => exact fun a b => a _ b
    | cons e es ih =>
      intro s j h a b
      exact ih (s := ({ s with line := es } : LSt M L V).works1 e) (fun y hy => new_works1 e (s := ({ s with line := es } : LSt M L V)) a hy) b
  exact fun es {s j h} n hh => all es (fun y hy => by rw [n] at hy; cases hy) hh

end Tasks.LSt
