import TasksAsLeans.Others

/-!
# What a step of slean's leaves alone

`moves_frame`: a thread that doesn't move is as before, but that it may have been told, and may have its place back if it has been. A thread that's new waits for nothing.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 s2 : LSt M L V} {i j : Thr} {loc : Tid → Option Place}

structure Frame2 (j : Thr) (s s1 : LSt M L V) : Prop where
  thread : ∀ h, s.threads j = some h → ∃ tb lb, s1.threads j = some { h with told := tb, lends := lb } ∧ (h.told = true → tb = true) ∧ (lb = h.lends ∨ (lb = false ∧ tb = true))
  new : s.threads j = none → ∀ h, s1.threads j = some h → h.waits = none
  kind : ∀ t x, s.tasks t = some x → ∃ x', s1.tasks t = some x' ∧ x'.kind = x.kind

namespace Frame2

theorem trans (g : Frame2 j s s1) (k : Frame2 j s1 s2) : Frame2 j s s2 := by
  refine ⟨fun h hh => ?_, fun hn h hh => ?_, fun t x hx => ?_⟩
  · obtain ⟨tb, lb, h1, a1, b1⟩ := g.thread h hh
    obtain ⟨tb', lb', h2, a2, b2⟩ := k.thread _ h1
    refine ⟨tb', lb', h2, fun q => a2 (a1 q), ?_⟩
    rcases b2 with b2 | b2
    · have b2 : lb' = lb := b2
      rcases b1 with b1 | ⟨b1, c1⟩
      · exact .inl (b2.trans b1)
      · exact .inr ⟨b2.trans b1, a2 c1⟩
    · exact .inr b2
  · cases h1 : s1.threads j with
    | none => exact k.new h1 h hh
    | some y =>
      obtain ⟨tb, lb, h2, _⟩ := k.thread y h1
      rw [hh] at h2; cases h2; exact g.new hn y h1
  · obtain ⟨x1, h1, k1⟩ := g.kind t x hx
    obtain ⟨x2, h2, k2⟩ := k.kind t x1 h1
    exact ⟨x2, h2, k2.trans k1⟩

theorem same (h1 : s1.threads j = s.threads j) (h2 : ∀ t x, s.tasks t = some x → ∃ x', s1.tasks t = some x' ∧ x'.kind = x.kind) : Frame2 j s s1 :=
  ⟨fun h hh => ⟨h.told, h.lends, h1.trans hh, id, .inl rfl⟩, (fun hn h hh => by rw [h1, hn] at hh; cases hh), h2⟩
theorem same' (h1 : s1.threads = s.threads) (h2 : s1.tasks = s.tasks) : Frame2 j s s1 := same (by rw [h1]) fun _ x hx => ⟨x, by rw [h2]; exact hx, rfl⟩
theorem refl : Frame2 j s s := same' rfl rfl

theorem goesAs (n : i ≠ j) (fs : List (LFr L)) (w : Bool) : Frame2 j s (s.goesAs i fs w) := same (by simp [LSt.goesAs, upd, Ne.symm n]) fun _ x hx => ⟨x, hx, rfl⟩
theorem goes (n : i ≠ j) (fs : List (LFr L)) : Frame2 j s (s.goes i fs) := goesAs n fs _
theorem setThread (n : i ≠ j) (h : LTh L) : Frame2 j s (s.setThread i h) := same (by simp [LSt.setThread, upd, Ne.symm n]) fun _ x hx => ⟨x, hx, rfl⟩
theorem setTask {t : Tid} {y : Task L V} (hk : ∀ x, s.tasks t = some x → y.kind = x.kind) : Frame2 j s (s.setTask t y) := same rfl fun d x hx => by
  simp only [LSt.setTask, upd]; split
  · next e => subst e; exact ⟨y, rfl, hk x hx⟩
  · exact ⟨x, hx, rfl⟩
theorem begins {t : Tid} {l : L} (h : s.begins t = some (s1, l)) : Frame2 j s s1 := by
  simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨f, c⟩, _, h⟩ := h
  cases h; exact setTask fun y hy => by rw [hx] at hy; cases hy; rfl
theorem tells (b : Bool) : Frame2 j s (s.tells b) := by
  unfold LSt.tells; split
  · refine ⟨fun h hh => ?_, fun hn h hh => ?_, fun _ x hx => ⟨x, hx, rfl⟩⟩
    · dsimp only; rw [hh, Option.map_some]
      split
      · exact ⟨true, h.lends, rfl, fun _ => rfl, .inl rfl⟩
      · exact ⟨h.told, h.lends, rfl, id, .inl rfl⟩
    · dsimp only at hh; rw [hn] at hh; cases hh
  · exact refl
theorem tellsEarly (b : Bool) : Frame2 j s (s.tellsEarly b) := by
  unfold LSt.tellsEarly; split
  · refine ⟨fun h hh => ?_, fun hn h hh => ?_, fun _ x hx => ⟨x, hx, rfl⟩⟩
    · dsimp only; rw [hh, Option.map_some]
      split
      · exact ⟨true, h.lends, rfl, fun _ => rfl, .inl rfl⟩
      · exact ⟨h.told, h.lends, rfl, id, .inl rfl⟩
    · dsimp only at hh; rw [hn] at hh; cases hh
  · exact refl
/-- The thread `i` has its place back, and has been told. -/
theorem gives {h : LTh L} (hi : s.threads i = some h) (ht : h.told = true) : Frame2 j s (s.gives i h) := by
  by_cases n : i = j
  · subst n
    refine ⟨fun y hy => ⟨h.told, false, ?_, fun _ => ht, .inr ⟨rfl, ht⟩⟩, fun hn y _ => (by rw [hi] at hn; cases hn), fun _ x hx => ⟨x, hx, rfl⟩⟩
    rw [hi] at hy; cases hy
    simp [LSt.gives, LSt.setThread, upd]
  · exact setThread n _

theorem keeps (k : Keeps s s1) : ∀ t x, s.tasks t = some x → ∃ x', s1.tasks t = some x' ∧ x'.kind = x.kind := fun t x hx => by
  have q := k t
  rw [hx] at q
  cases h : s1.tasks t with
  | none => rw [h] at q; cases q
  | some z => rw [h] at q; simp only [Option.map_some, Option.some.injEq] at q; exact ⟨z, rfl, show (bare z).kind = (bare x).kind by rw [q]⟩

/-- The line is worked off. -/
theorem locked (g : s.GoodAt P [] loc) : Frame2 j s s.locked :=
  ⟨fun h hh => ⟨h.told, h.lends, locked_thread g hh, id, .inl rfl⟩, fun hn _h hh => (GoodAt.newThread s.line hn hh).1,
    keeps (locked_keeps s)⟩

/-- All that's handed on. -/
theorem handsOn {φ : Tid → Option (Task L V) → Option (Task L V)} (n : i ≠ j) (hφ : ∀ t x, s.tasks t = some x → ∃ x', φ t (some x) = some x' ∧ x'.kind = x.kind) {fs : List (LFr L)} (h : s.handsOn φ i fs = some s1) :
    Frame2 j s s1 := by
  have g0 : ∀ ln, Frame2 j s ({ s with tasks := fun d => φ d (s.tasks d), line := ln } : LSt M L V) := fun ln => same rfl fun t x hx => by obtain ⟨x', h1, h2⟩ := hφ t x hx; exact ⟨x', by dsimp only; rw [hx]; exact h1, h2⟩
  unfold LSt.handsOn at h
  generalize Line.upTo s (Line.left fs).1 = u at h
  rcases u with ⟨now, _ | ⟨t, rest⟩⟩
  · dsimp only at h
    simp only [Option.some.injEq] at h
    rw [← h]
    exact ((g0 _).trans (goesAs n _ _)).trans (tells _)
  · dsimp only at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    rw [← h]
    exact (((((g0 s.line).trans (begins ha)).trans (same' (s1 := ({ a.1 with line := a.1.line ++ cutEntry now } : LSt M L V)) rfl rfl)).trans (goes n _)).trans (tells _)).trans (tellsEarly _)

end Frame2

/-! ## A single entry, and what starts -/

theorem works1_apart {e : Entry} (a : s.Apart j) (n : ∀ t ∈ e.free, t + 1 ≠ j) : (s.works1 e).threads j = s.threads j := by
  have ⟨a0, e0⟩ : (s.spare (s.none_ e.settle) e).Apart j ∧ (s.spare (s.none_ e.settle) e).threads j = s.threads j := by
    unfold spare one; split
    · split <;> exact ⟨a, rfl⟩
    · exact ⟨a, rfl⟩
  have ⟨a1, e1⟩ := hands_apart (s.none_ e.settle) (late := e.late) e.free a0 n
  rw [works1_any]
  exact (starts_apart _ a1).2.trans (e1.trans e0)

theorem Frame2.works1 (g : s.GoodAt P [] loc) {e : Entry} {es : List Entry} (h : s.line = e :: es) : Frame2 j s (({ s with line := es } : LSt M L V).works1 e) := by
  have q0 : Frame2 j s ({ s with line := es } : LSt M L V) := Frame2.same' rfl rfl
  have ap : ∀ y, s.threads j = some y → (({ s with line := es } : LSt M L V).works1 e).threads j = some y := fun y hy => by
    have n : ∀ t, s.Has t → t + 1 ≠ j := fun t ht q => by have := (g.has_thread ht).1; rw [q, hy] at this; cases this
    exact (works1_apart (s := ({ s with line := es } : LSt M L V)) (fun p t ht => n t (.inl ⟨p, ht⟩)) fun t ht => n t (.inr ⟨e, by rw [h]; exact List.mem_cons_self .., ht⟩)).trans hy
  exact ⟨fun y hy => ⟨y.told, y.lends, ap y hy, id, .inl rfl⟩, fun hn y hy => (new_works1 e (s := ({ s with line := es } : LSt M L V)) (fun z hz => by rw [show ({ s with line := es } : LSt M L V).threads j = s.threads j from rfl, hn] at hz; cases hz) hy).1,
    Frame2.keeps ((Keeps.of_tasks rfl : Keeps s ({ s with line := es } : LSt M L V)).trans (works1_keeps _ e))⟩

/-- What starts at the end of a hold. -/
theorem Frame2.starts (g : s.GoodAt P [] loc) : Frame2 j s s.starts := by
  show Frame2 j s (LSt.starts.go s.queued s)
  refine ⟨fun y hy => ⟨y.told, y.lends, ?_, id, .inl rfl⟩, fun hn y hy => (new_start _ (fun z hz => by rw [hn] at hz; cases hz) hy).1, Frame2.keeps (starts_go_keeps _ s)⟩
  have n : ∀ t, s.Has t → t + 1 ≠ j := fun t ht q => by have := (g.has_thread ht).1; rw [q, hy] at this; cases this
  exact (starts_apart _ (fun p t ht => n t (.inl ⟨p, ht⟩))).2.trans hy

end Tasks.LSt

#print axioms Tasks.LSt.Frame2.locked
#print axioms Tasks.LSt.Frame2.handsOn
#print axioms Tasks.LSt.Frame2.works1
