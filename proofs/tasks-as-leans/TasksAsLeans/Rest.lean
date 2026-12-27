import TasksAsLeans.Final

/-! # While the line is worked off, no thread changes that's there already -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V}

/-- No task of the queue's gets the thread `j`. -/
def Apart (s : LSt M L V) (j : Thr) : Prop := ∀ p, ∀ t ∈ s.queue p, t + 1 ≠ j

theorem Apart.first {s s' : LSt M L V} {j : Thr} {t : Tid} (a : s.Apart j) (h : s.first = some (t, s')) : t + 1 ≠ j ∧ s'.Apart j ∧ s'.threads = s.threads := by
  obtain ⟨p, ts, _, e, rfl⟩ := first_is h
  refine ⟨a p t (by simp [e]), fun p' u hu => ?_, rfl⟩
  simp only [upd] at hu
  split at hu
  · exact a p u (by simp [e, hu])
  · exact a p' u hu

theorem Apart.hand {s : LSt M L V} {j : Thr} (a : s.Apart j) (new : Bool) {t : Tid} (n : t + 1 ≠ j) {late : Bool} : (s.hand new t late).Apart j := fun p u hu => by
  unfold LSt.hand at hu
  split at hu
  · exact a p u hu
  · split at hu
    · exact a p u hu
    · split at hu
      · simp only [upd] at hu
        split at hu
        · rcases List.mem_append.mp hu with h | h
          · exact a _ u h
          · cases List.mem_singleton.mp h; exact n
        · next q _ _ =>
          have : (s.one new (s.max + s.lent)).queue = s.queue := by unfold LSt.one; split <;> rfl
          first | exact a p u hu | exact a p u (this ▸ hu)
      · split at hu <;> exact a p u hu
      · exact a p u hu

theorem hands_apart {j : Thr} (new : Bool) {late : Bool} : ∀ (ts : List Tid) {s : LSt M L V}, s.Apart j → (∀ t ∈ ts, t + 1 ≠ j) →
    (ts.foldl (fun s t => s.hand new t late) s).Apart j ∧ (ts.foldl (fun s t => s.hand new t late) s).threads j = s.threads j
  | [], _, a, _ => ⟨a, rfl⟩
  | t :: ts, s, a, n => by
    have n1 := n t (List.mem_cons_self ..)
    have ⟨b, e⟩ := hands_apart new (late := late) ts (a.hand new n1 (late := late)) fun u hu => n u (List.mem_cons_of_mem _ hu)
    exact ⟨b, e.trans (hand_thread n1)⟩

theorem starts_apart {j : Thr} : ∀ (n : Nat) {s : LSt M L V}, s.Apart j → (starts.go n s).Apart j ∧ (starts.go n s).threads j = s.threads j
  | 0, s, a => ⟨fun p u hu => a p u (by rw [← allLeave_queue s]; exact hu), congrFun (allLeave_threads s) j⟩
  | n + 1, s, a => by
    unfold starts.go
    split
    · exact ⟨a, rfl⟩
    · cases hf : s.first with
      | none => exact ⟨fun p u hu => a p u (by rw [← allLeave_queue s]; exact hu), congrFun (allLeave_threads s) j⟩
      | some b =>
        obtain ⟨t, s1⟩ := b
        obtain ⟨n1, a1, e1⟩ := a.first hf
        dsimp only
        split
        · have ⟨b, e⟩ := starts_apart n a1; exact ⟨b, e.trans (by rw [e1])⟩
        · cases hb : s1.begins t with
          | none => exact ⟨a1, by rw [e1]⟩
          | some b =>
            obtain ⟨s2, l⟩ := b
            obtain ⟨b1, b2, _⟩ := begins_threads hb
            have a2 : (s2.add t l true false).Apart j := fun p u hu => a1 p u (b2 ▸ hu)
            have ⟨c, e⟩ := starts_apart n a2
            refine ⟨c, e.trans ?_⟩
            simp only [LSt.add, upd, Ne.symm n1, ↓reduceIte, b1, e1]

theorem go_apart {j : Thr} : ∀ (es : List Entry) {s : LSt M L V}, s.Apart j →
    (∀ e ∈ es, ∀ t ∈ e.free, t + 1 ≠ j) → (locked.go es s).threads j = s.threads j
  | [], _, _, _ => rfl
  | e :: es, s, a, n => by
    have ⟨a0, e0⟩ : (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e).Apart j ∧
        (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e).threads j = s.threads j := by
      unfold spare one; split
      · split <;> exact ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
    have ⟨a1, e1⟩ := hands_apart (({ s with line := es } : LSt M L V).none_ e.settle) (late := e.late) e.free a0 (n e (List.mem_cons_self ..))
    have ⟨a2, e2⟩ := starts_apart ((e.free.foldl (fun a t => a.hand (({ s with line := es } : LSt M L V).none_ e.settle) t e.late)
      (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e)).queued) a1
    have w : ({ s with line := es } : LSt M L V).works1 e = starts.go ((e.free.foldl (fun a t => a.hand (({ s with line := es } : LSt M L V).none_ e.settle) t e.late)
        (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e)).queued)
        (e.free.foldl (fun a t => a.hand (({ s with line := es } : LSt M L V).none_ e.settle) t e.late)
          (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e)) := rfl
    simp only [locked.go]
    rw [w]
    exact (go_apart es a2 fun e' he => n e' (List.mem_cons_of_mem _ he)).trans (e2.trans (e1.trans e0))

/-- **A thread that's there stays as it is.** -/
theorem locked_thread {s : LSt M L V} {loc : Tid → Option Place} (g : s.GoodAt P [] loc) {j : Thr}
    {h : LTh L} (e : s.threads j = some h) : s.locked.threads j = some h := by
  have n : ∀ t, s.Has t → t + 1 ≠ j := fun t ht e' => by have := (g.has_thread ht).1; rw [e', e] at this; cases this
  exact (go_apart s.line (fun p t ht => n t (.inl ⟨p, ht⟩)) fun e' he t ht => n t (.inr ⟨e', he, ht⟩)).trans e

/-- A task that has begun has no code later on either. -/
def NoBack (s s' : LSt M L V) : Prop := ∀ t x, s.tasks t = some x → x.code = none → s'.tasks t = some x

theorem NoBack.refl (s : LSt M L V) : NoBack s s := fun _ _ h _ => h
theorem NoBack.trans {a b c : LSt M L V} (h : NoBack a b) (k : NoBack b c) : NoBack a c := fun t x hx hc => k t x (h t x hx hc) hc
theorem NoBack.of_tasks {s s' : LSt M L V} (h : s'.tasks = s.tasks) : NoBack s s' := fun t x hx _ => by rw [h]; exact hx

theorem begins_noBack {s s' : LSt M L V} {t : Tid} {l : L} (h : s.begins t = some (s', l)) : NoBack s s' := fun u y hy hc => by
  simp only [begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨f, c⟩, hc', h⟩ := h
  cases h
  have : u ≠ t := fun e => by subst e; rw [hx] at hy; cases hy; rw [hc] at hc'; cases hc'
  simp [setTask, upd, this, hy]

theorem hand_noBack (s : LSt M L V) (new : Bool) (t : Tid) {late : Bool} : NoBack s (s.hand new t late) := by
  unfold LSt.hand
  split
  · exact .refl s
  · split
    · exact .refl s
    · split
      · exact .of_tasks (one_tasks s new _)
      · split <;> exact .of_tasks rfl
      · exact .refl s

theorem hands_noBack (new : Bool) {late : Bool} : ∀ (ts : List Tid) (s : LSt M L V), NoBack s (ts.foldl (fun s t => s.hand new t late) s)
  | [], s => .refl s
  | t :: ts, s => (hand_noBack s new t).trans (hands_noBack new ts _)

theorem starts_noBack : ∀ (n : Nat) (s : LSt M L V), NoBack s (starts.go n s)
  | 0, s => .of_tasks (allLeave_tasks s)
  | n + 1, s => by
    unfold starts.go
    split
    · exact .refl s
    · split
      · exact .of_tasks (allLeave_tasks s)
      · next h =>
        have k := NoBack.of_tasks (first_tasks h)
        split
        · exact k.trans (starts_noBack n _)
        · split
          · next s2 l h' => exact k.trans ((begins_noBack h').trans (NoBack.trans (b := s2.add _ l true false) (.of_tasks rfl) (starts_noBack n _)))
          · exact k

theorem go_noBack : ∀ (es : List Entry) (s : LSt M L V), NoBack s (locked.go es s)
  | [], s => .refl s
  | e :: es, s => by
    simp only [locked.go]
    refine NoBack.trans (b := ({ s with line := es } : LSt M L V).works1 e) ?_ (go_noBack es _)
    unfold works1 LSt.starts
    exact NoBack.trans (NoBack.trans (b := ({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e) (.of_tasks (spare_tasks _ _ _)) (hands_noBack _ _ _)) (starts_noBack _ _)

/-- **A task that has begun is as it was, with the line worked off.** -/
theorem locked_begun (s : LSt M L V) {t : Tid} {x : Task L V} (hx : s.tasks t = some x)
    (hc : x.code = none) : s.locked.tasks t = some x := go_noBack s.line s t x hx hc

end Tasks.LSt

#print axioms Tasks.LSt.locked_thread
#print axioms Tasks.LSt.locked_begun
