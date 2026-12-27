import TasksAsLeans.Locked

/-!
# What the invariant gives

`Good` implies what the theorems about a hold ask of the state (`Shape`, `Queue`, `Waits`, `Lends`), and what `locked_tr` asks (`Sees`).
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place} {lim : List Tid}

theorem CanBegin.code {T : Table L V} {x : Task L V} (h : CanBegin T x) (hd : x.dead = false) : x.code.isSome := by
  rcases h with h | ⟨f, c, h, _⟩
  · rw [h] at hd; cases hd
  · rw [h]; rfl

theorem GoodAt.toQueue (g : s.GoodAt P lim loc) : s.Queue := ⟨fun p => ⟨g.nodup (.queue p), fun t ht => by
  obtain ⟨x, hx, _, _, hk, hc⟩ := g.task t _ ((g.mem (.queue p) t).mp ht)
  exact ⟨x, hx, hk, hc.code⟩⟩, fun p t ht => g.own t _ ((g.mem (.queue p) t).mp ht) (by simp)⟩

theorem Stack.shows {T : Table L V} {i : Thr} : ∀ {fs : List (LFr L)}, Stack T i fs → (fs.filterMap LFr.abs).length = fs.length
  | [], _ => rfl
  | .runs none _ :: fs, h => by obtain ⟨rfl, _⟩ := h; rfl
  | .runs (some t) _ :: fs, h => by simp [LFr.abs, Stack.shows h.2]
  | .looked t _ _ :: fs, h => by simp [LFr.abs, Stack.shows h.2]
  | .adds t _ :: fs, h => by simp [LFr.abs, Stack.shows h.2]
  | .starts t :: fs, h => by obtain ⟨rfl, _⟩ := h; rfl
  | .hands _ :: fs, h => by
    have h' : Stack T i fs := h
    simp [LFr.abs, Stack.shows h']

theorem ThreadOk.shows {T : Table L V} {i : Thr} {h : LTh L} (g : ThreadOk P T i h) : (h.frames.filterMap LFr.abs) ≠ [] := by
  intro c
  have := Stack.shows g.stack
  rw [c] at this
  exact g.more (List.length_eq_zero_iff.mp this.symm)

theorem GoodAt.toShape (g : s.GoodAt P lim loc) : s.Shape P := fun i h e => by
  have gt := g.thread i h e
  have w := gt.waits
  have ne : (h.frames.filterMap LFr.abs).isEmpty = false := by simpa using gt.shows
  unfold WaitsOk at w
  cases hw : h.waits with
  | none =>
    rw [hw] at w
    simp [LSt.thread, ne, hw, w.1]
  | some ts =>
    rw [hw] at w
    obtain ⟨c, l, fs, hf, _, _⟩ := w
    have e1 : h.frames.filterMap LFr.abs = .runs c l :: fs.filterMap LFr.abs := by rw [hf]; rfl
    cases hl : (h.lends || h.asked) with
    | true => simp [LSt.thread, e1, hw, hl]
    | false =>
      simp only [LSt.thread, e1, hw, hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals simp_all

theorem GoodAt.toLends (g : s.GoodAt P lim loc) {i : Thr} {h : LTh L} (e : s.threads i = some h) (hl : h.lends = true) : s.Lends P h := by
  have w := (g.thread i h e).waits
  unfold WaitsOk at w
  cases hw : h.waits with
  | none => rw [hw] at w; rw [w.1] at hl; cases hl
  | some ts =>
    rw [hw] at w
    obtain ⟨c, l, fs, hf, ht, h1 | h1⟩ := w
    · obtain ⟨t, k, a, rfl, pc, _⟩ := h1
      exact ⟨t, c, l, k, fs, hf, a, hw, (pc hl).1, fun h => by
        have := ht h
        simp only [List.any_cons, List.any_nil, Bool.or_false] at this
        exact this, (pc hl).2⟩
    · rw [h1.2] at hl; cases hl

theorem GoodAt.toWaits (g : s.GoodAt P lim loc) : Waits P s where
  shape := g.toShape
  told i h e ht := by
    have w := (g.thread i h e).waits
    unfold WaitsOk at w
    cases hw : h.waits with
    | none => rw [hw] at w; rw [w.2.1] at ht; cases ht
    | some ts => rw [hw] at w; obtain ⟨c, l, fs, _, h1, _⟩ := w; exact h1 ht
  wait i h e ts hw := by
    have w := (g.thread i h e).waits
    unfold WaitsOk at w
    rw [hw] at w
    obtain ⟨c, l, fs, hf, _⟩ := w
    exact ⟨c, l, fs, hf⟩
  over i hi := g.threads i (Nat.lt_of_succ_le hi)

/-- The tasks that the queue or the line has. -/
def Has (s : LSt M L V) (t : Tid) : Prop := (∃ p, t ∈ s.queue p) ∨ ∃ e ∈ s.line, t ∈ e.free

theorem GoodAt.has_loc (g : s.GoodAt P lim loc) {t : Tid} (h : s.Has t) : (∃ p, loc t = some (.queue p)) ∨ loc t = some .line := by
  rcases h with ⟨p, h⟩ | ⟨e, he, h⟩
  · exact .inl ⟨p, (g.mem (.queue p) t).mp h⟩
  · exact .inr ((g.mem .line t).mp (List.mem_flatMap.mpr ⟨e, he, h⟩))

theorem GoodAt.has_thread (g : s.GoodAt P lim loc) {t : Tid} (h : s.Has t) : s.threads (t + 1) = none ∧ t < s.nextTask := by
  rcases g.has_loc h with ⟨p, h⟩ | h
  · obtain ⟨x, hx, _⟩ := g.task t _ h
    exact ⟨g.own t _ h (by simp), (g.there t).mp (by simp [hx])⟩
  · obtain ⟨x, hx, _⟩ := g.task t _ h
    exact ⟨g.own t _ h (by simp), (g.there t).mp (by simp [hx])⟩

theorem GoodAt.has_can (g : s.GoodAt P lim loc) {t : Tid} (h : s.Has t) : ∃ x, s.tasks t = some x ∧ x.val = none ∧ CanBegin s.tasks x := by
  rcases g.has_loc h with ⟨p, h⟩ | h
  · obtain ⟨x, hx, hv, _, _, hc⟩ := g.task t _ h; exact ⟨x, hx, hv, hc⟩
  · obtain ⟨x, hx, hv, _, _, hc⟩ := g.task t _ h; exact ⟨x, hx, hv, hc⟩

/-- **What the line or the queue has takes its value from one that has it already,** so it doesn't see a value that's stored now. -/
theorem GoodAt.from_ (g : s.GoodAt P lim loc) {t : Tid} (h : s.Has t) {x : Task L V} {f : Tid} {c : Option V → L} (hx : s.tasks t = some x)
    (hc : x.code = some (some f, c)) : s.has f = true ∨ x.dead = true := by
  obtain ⟨y, hy, _, d | ⟨f', c', e, v⟩⟩ := g.has_can h
  · rw [hx] at hy; cases hy; exact .inr d
  · rw [hx] at hy; cases hy; rw [hc] at e; cases e; exact .inl (v f rfl)

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.toShape
#print axioms Tasks.LSt.GoodAt.toLends
#print axioms Tasks.LSt.GoodAt.from_
