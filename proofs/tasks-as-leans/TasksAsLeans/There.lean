import TasksAsLeans.Follow

/-!
# What working the line off leaves alone, and the first step that's followed

The memory stays, and so does the thread `i` where no task still gets it (`Fresh`): what a thread does next is the same with the line worked off.
-/

namespace Tasks.LSt
variable {M L V : Type} {i : Thr}

/-- The memory and the thread `i` are those of `s`. -/
def There (i : Thr) (s s' : LSt M L V) : Prop := s'.threads i = s.threads i ∧ s'.mem = s.mem

theorem There.refl (s : LSt M L V) : There i s s := ⟨rfl, rfl⟩
theorem There.trans {a b c : LSt M L V} (h : There i a b) (k : There i b c) : There i a c := ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem one_there (s : LSt M L V) (new : Bool) (most : Nat) : There i s (s.one new most) := by
  unfold one; split <;> exact ⟨rfl, rfl⟩

theorem first_there {s s' : LSt M L V} {t : Tid} (h : s.first = some (t, s')) : There i s s' := by
  unfold first at h
  obtain ⟨p, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem begins_there {s s' : LSt M L V} {t : Tid} {l : L} (h : s.begins t = some (s', l)) : There i s s' := by
  simp only [begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, _, ⟨f, c⟩, _, h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem add_there (s : LSt M L V) (t : Tid) (l : L) (w b : Bool) (n : t + 1 ≠ i) : There i s (s.add t l w b) := by
  refine ⟨?_, rfl⟩
  simp only [add, upd]
  split
  · next e => exact absurd e.symm n
  · rfl

theorem hand_mem (s : LSt M L V) (new : Bool) (t : Tid) {late : Bool} : (s.hand new t late).mem = s.mem := by
  unfold hand
  split
  · rfl
  · split
    · rfl
    · split
      · exact (one_there (i := 0) s new _).2
      · split <;> rfl
      · rfl

theorem ownThread_there (s : LSt M L V) (t : Tid) (n : t + 1 ≠ i) : There i s (s.ownThread t) := by
  refine ⟨?_, rfl⟩
  simp only [ownThread, upd]
  split
  · next e => exact absurd e.symm n
  · rfl

theorem hand_there {s : LSt M L V} (g : s.Fresh i) (new : Bool) (t : Tid) {late : Bool} : There i s (s.hand new t late) := by
  unfold hand
  split
  · exact .refl s
  · next x hx =>
    split
    · exact .refl s
    · split
      · exact ⟨(one_there (i := i) s new _).1, (one_there (i := i) s new _).2⟩
      · split
        · next hc => exact ownThread_there _ _ fun e => by rw [g t x hx e] at hc; cases hc
        · exact .refl s
      · exact .refl s

theorem hands_there (new : Bool) {late : Bool} : ∀ (ts : List Tid) {s : LSt M L V}, s.Fresh i → There i s (ts.foldl (fun s t => s.hand new t late) s)
  | [], s, _ => .refl s
  | t :: ts, _, g => (hand_there g new t).trans (hands_there new ts (hand_own (m := id) (f := id) g new t).2)

theorem allLeave_there (s : LSt M L V) : There i s s.allLeave := by obtain ⟨n, h⟩ := allLeave_is s; rw [h]; exact ⟨rfl, rfl⟩

theorem starts_go_there : ∀ (n : Nat) {s : LSt M L V}, s.Fresh i → There i s (starts.go n s)
  | 0, s, _ => allLeave_there s
  | n + 1, s, g => by
    unfold starts.go
    split
    · exact .refl s
    · split
      · exact allLeave_there s
      · next h =>
        split
        · exact (first_there h).trans (starts_go_there n (g.first h))
        · split
          · next h' =>
            have ⟨ne, g'⟩ := (g.first h).begins h'
            exact (first_there h).trans ((begins_there h').trans ((add_there _ _ _ _ _ ne).trans (starts_go_there n (g'.of_tasks rfl))))
          · exact first_there h

theorem starts_there {s : LSt M L V} (g : s.Fresh i) : There i s s.starts := by
  unfold starts; exact starts_go_there _ g

theorem works1_there {s : LSt M L V} (g : s.Fresh i) (e : Entry) : There i s (s.works1 e) := by
  unfold works1
  dsimp only
  have g0 := (spare_own (m := id) (f := id) g (s.none_ e.settle) e).2
  have h0 : There i s (s.spare (s.none_ e.settle) e) := by
    unfold spare; split
    · exact one_there s _ _
    · exact .refl s
  have h1 := h0.trans (hands_there (s.none_ e.settle) (late := e.late) e.free g0)
  have g1 := (hands_own (m := id) (f := id) (s.none_ e.settle) (late := e.late) e.free g0).2
  generalize e.free.foldl (fun s_1 t => s_1.hand (s.none_ e.settle) t e.late) (s.spare (s.none_ e.settle) e) = s1 at h1 g1 ⊢
  exact h1.trans (starts_there g1)

theorem go_there : ∀ (es : List Entry) {s : LSt M L V}, s.Fresh i → There i s (locked.go es s)
  | [], s, _ => .refl s
  | e :: es, s, g => by
    simp only [locked.go]
    have g0 : ({ s with line := es } : LSt M L V).Fresh i := g.of_tasks rfl
    have h := works1_there g0 e
    exact There.trans ⟨h.1, h.2⟩ (go_there es (works1_own (m := id) (f := id) g0 e).2)

theorem locked_there {s : LSt M L V} (g : s.Fresh i) : There i s s.locked := go_there s.line g

/-- **A step with the memory is that step of official Lean's.** -/
theorem mem_followed (P : Prog M L V) {s : LSt M L V} {c : Option Tid} {l l' : L} {fs : List (LFr L)} {w : Bool}
    {f : M → Option (M × L)} {m : M} (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    (a : P.act l = .mem f) (e : f s.mem = some (m, l')) :
    Official.moves P (s.abs P) (.thread i) = some ((({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs)).abs P) := by
  have own : ({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs) = s.own (fun _ => m) i (fun _ => .runs c l' :: fs) := by
    simp only [goes, goesAs, LSt.own, isWorker, h]
    congr 1; funext j
    simp only [upd]
    split
    · next e => subst e; simp [h]
    · next n => cases s.threads j <;> simp
  have ⟨ht, hm⟩ := locked_there g
  rw [own]
  unfold abs
  rw [locked_own g]
  generalize s.locked = s1 at ht hm ⊢
  rw [h] at ht
  have at_ : (s1.threads i).bind (s1.thread P) = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w } := by
    rw [ht]; simp [LSt.thread, LFr.abs]
  simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, a, hm, e]
  simp only [State.goes, LSt.own, at_]
  congr 2
  funext j
  simp only [upd]
  split
  · next e => subst e; simp [ht, LSt.thread, LFr.abs]
  · next n => cases s1.threads j <;> simp <;> rfl

end Tasks.LSt

#print axioms Tasks.LSt.locked_there
#print axioms Tasks.LSt.mem_followed
