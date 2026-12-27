import TasksAsLeans.Value

/-!
# What's handed on, and what's left to the thread

`GoodAt.split`: the tasks in the limbo and those in the thread's lists are divided anew between the two. With `valued` and `beginsOn` that's every end.
`locked_other`: a task that's neither in the line nor in the queue is the same with the line worked off, its code too.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place} {i : Thr} {h0 : LTh L}

/-- Two places divide their tasks anew. -/
theorem placed_split {a a' : Place → List Tid} (m : ∀ pl t, t ∈ a pl ↔ loc t = some pl) (n : ∀ pl, (a pl).Nodup) {A B : Place} (ne : A ≠ B)
    (p : (a A ++ a B).Perm (a' A ++ a' B)) (others : ∀ pl, pl ≠ A → pl ≠ B → a' pl = a pl) :
    (∀ pl u, u ∈ a' pl ↔ (if (a' A).contains u then some A else if (a' B).contains u then some B else loc u) = some pl) ∧ ∀ pl, (a' pl).Nodup := by
  have dis : (a A ++ a B).Nodup := List.nodup_append.mpr ⟨n A, n B, fun u hu w hw e => by
    subst e; have q := (m A u).mp hu; rw [(m B u).mp hw] at q; exact ne (Option.some.inj q).symm⟩
  have dis' := p.nodup_iff.mp dis
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp dis'
  have from_ : ∀ u, (u ∈ a' A ∨ u ∈ a' B) ↔ (loc u = some A ∨ loc u = some B) := fun u => by
    rw [← m A u, ← m B u, ← List.mem_append, ← List.mem_append]; exact p.mem_iff.symm
  constructor
  · intro pl u
    by_cases h1 : u ∈ a' A
    · have c : (a' A).contains u = true := by simpa using h1
      simp only [c, ↓reduceIte, Option.some.injEq]
      by_cases e1 : pl = A
      · subst e1; simp [h1]
      · refine ⟨fun h => ?_, fun h => absurd h.symm e1⟩
        by_cases e2 : pl = B
        · subst e2; exact absurd rfl (n3 u h1 u h)
        · rw [others pl e1 e2] at h
          have q := (m pl u).mp h
          rcases (from_ u).mp (.inl h1) with q' | q'
          · rw [q'] at q; exact Option.some.inj q
          · rw [q'] at q; exact absurd (Option.some.inj q).symm e2
    · have c : (a' A).contains u = false := by simpa using h1
      simp only [c, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : u ∈ a' B
      · have c2 : (a' B).contains u = true := by simpa using h2
        simp only [c2, ↓reduceIte, Option.some.injEq]
        by_cases e2 : pl = B
        · subst e2; simp [h2]
        · refine ⟨fun h => ?_, fun h => absurd h.symm e2⟩
          by_cases e1 : pl = A
          · subst e1; exact absurd h h1
          · rw [others pl e1 e2] at h
            have q := (m pl u).mp h
            rcases (from_ u).mp (.inr h2) with q' | q'
            · rw [q'] at q; exact absurd (Option.some.inj q).symm e1
            · rw [q'] at q; exact Option.some.inj q
      · have c2 : (a' B).contains u = false := by simpa using h2
        simp only [c2, Bool.false_eq_true, ↓reduceIte]
        have no : ¬ (loc u = some A ∨ loc u = some B) := fun h => ((from_ u).mpr h).elim h1 h2
        by_cases e1 : pl = A
        · subst e1; exact ⟨fun h => absurd h h1, fun h => absurd (.inl h) no⟩
        · by_cases e2 : pl = B
          · subst e2; exact ⟨fun h => absurd h h2, fun h => absurd (.inr h) no⟩
          · rw [others pl e1 e2]; exact m pl u
  · intro pl
    by_cases e1 : pl = A
    · subst e1; exact n1
    · by_cases e2 : pl = B
      · subst e2; exact n2
      · rw [others pl e1 e2]; exact n pl

/-- **What's in the limbo and in the thread's lists is divided anew,** and a dead task is over with the thread (`gone`). -/
theorem GoodAt.split {lim lim' : List Tid} (g : s.GoodAt P lim loc) (hi : s.threads i = some h0) {fs : List (LFr L)} {gone : Option Tid}
    (pm : (lim ++ leftOver h0.frames).Perm (lim' ++ leftOver fs)) (ru : running h0.frames = gone.toList ++ running fs) (gd : ∀ t, gone = some t → (s.tasks t).any (·.dead) = true)
    (st : Stack s.tasks i fs) (cal : ∀ f ∈ fs, f.calm = true) (bg : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none) :
    ∃ loc', (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).GoodAt P lim' loc' := by
  have lg : ∀ u, gone = some u → loc u = some (.runs i) := fun u e => (g.mem (.runs i) u).mp (by simp [at_, hi, ru, e])
  have p1 := placed_over g.mem g.nodup (A := .runs i) (gone := gone) (q := running fs) (by simp [at_, hi, ru])
  have p2 := placed_split (a' := (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).at_ lim') p1.1 p1.2 (A := .limbo) (B := .left i) (by simp) (by
      have e1 : (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).at_ lim' .limbo = lim' := by rw [then_at]
      have e2 : (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).at_ lim' (.left i) = leftOver fs := by rw [then_at]; simp only [↓reduceIte]; exact restOf_elim fs _ leftOver rfl
      rw [e1, e2]
      simp only [reduceCtorEq, ↓reduceIte, at_, hi, Option.elim_some]; exact pm) fun pl n1 n2 => by
      rw [then_at]
      cases pl with
      | limbo => exact absurd rfl n1
      | left j =>
        have nj : j ≠ i := fun e => n2 (e ▸ rfl)
        simp [nj, at_]
      | runs j =>
        by_cases nj : j = i
        · subst nj; simp only [↓reduceIte]; exact restOf_elim fs _ running rfl
        · simp [nj, at_]
      | _ => rfl
  have e1 : (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).at_ lim' .limbo = lim' := by rw [then_at]
  have e2 : (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).at_ lim' (.left i) = leftOver fs := by rw [then_at]; simp only [↓reduceIte]; exact restOf_elim fs _ leftOver rfl
  rw [e1, e2] at p2
  have ok := g.thread i h0 hi
  -- who's in the limbo or in the thread's lists was in one of them
  have was : ∀ u, (u ∈ lim' ∨ u ∈ leftOver fs) → loc u = some .limbo ∨ loc u = some (.left i) := fun u hu => by
    have : u ∈ lim ++ leftOver h0.frames := pm.mem_iff.mpr (List.mem_append.mpr hu)
    rcases List.mem_append.mp this with h | h
    · exact .inl ((g.mem .limbo u).mp h)
    · exact .inr ((g.mem (.left i) u).mp (by simp [at_, hi, h]))
  have ow : ∀ u pl, loc u = some pl → pl ≠ .runs (u + 1) → (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).threads (u + 1) = none := fun u pl h1 h2 => by
    have n := g.own u pl h1 h2
    rw [then_other fun e => by rw [e, hi] at n; cases n]; exact n
  refine ⟨_, g.then_ hi (fun u => gone = some u ∨ (u ∈ lim' ∨ u ∈ leftOver fs)) none p2 (same_later _) (fun _ e => by cases e)
    (fun u n => ⟨?_, rfl, fun y _ => ⟨y, rfl, rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩) (fun u c => ?_) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1))
    (fun y hy => ok.rest st cal bg y hy) (then_made g hi (by unfold restOf; split <;> simp))⟩
  · have n1 : lim'.contains u = false := by simpa using fun h => n (.inr (.inl h))
    have n2 : (leftOver fs).contains u = false := by simpa using fun h => n (.inr (.inr h))
    have n3 : ¬ gone = some u := fun h => n (.inl h)
    simp only [n1, n2, n3, Bool.false_eq_true, ↓reduceIte]
  · have here : ∃ x pl, s.tasks u = some x ∧ loc u = some pl := by
      rcases c with c | c
      · obtain ⟨x, hx, _⟩ := g.task u _ (lg u c); exact ⟨x, _, hx, lg u c⟩
      · rcases was u c with h | h <;> (obtain ⟨x, hx, _⟩ := g.task u _ h; exact ⟨x, _, hx, h⟩)
    obtain ⟨x, pl, hx, hl⟩ := here
    refine ⟨(g.there u).mp (by simp [hx]), x, hx, g.over u x hx, g.promise u x hx, g.dead u x hx, fun hn => ?_, fun pl' hp => ?_, fun pl' hp hn => ?_⟩
    · split at hn
      · cases hn
      · split at hn
        · cases hn
        · split at hn
          · next h => have := gd u h; rw [hx] at this; exact g.dead u x hx this
          · rw [hl] at hn; cases hn
    · have can : (u ∈ lim' ∨ u ∈ leftOver fs) → x.val = none ∧ x.promise = false ∧ CanBegin s.tasks x := fun h => by
        rcases was u h with q | q <;> (obtain ⟨x', hx', a1, a2, a3⟩ := g.task u _ q; rw [hx] at hx'; cases hx'; exact ⟨a1, a2, a3⟩)
      split at hp
      · next h => cases hp; exact can (.inl (by simpa using h))
      · split at hp
        · next h => cases hp; exact can (.inr (by simpa using h))
        · next h1 h2 =>
          split at hp
          · cases hp
          · next h3 => 
            rcases c with c | c | c
            · exact absurd c h3
            · exact absurd (by simpa using c) h1
            · exact absurd (by simpa using c) h2
    · split at hp
      · next h => rcases was u (.inl (by simpa using h)) with q | q <;> exact ow u _ q (by simp)
      · split at hp
        · next h => rcases was u (.inr (by simpa using h)) with q | q <;> exact ow u _ q (by simp)
        · split at hp
          · cases hp
          · exact ow u pl' hp hn

/-! ## A task that's neither in the line nor in the queue -/

theorem begins_other {s s' : LSt M L V} {t u : Tid} {l : L} (h : s.begins t = some (s', l)) (n : u ≠ t) : s'.tasks u = s.tasks u := by
  simp only [begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, _, ⟨f, c⟩, _, h⟩ := h
  cases h; simp [setTask, upd, n]

theorem hand_other {t u : Tid} (new : Bool) {late : Bool} (n : u ≠ t) (q : ∀ p, u ∉ s.queue p) : (s.hand new t late).tasks u = s.tasks u ∧ ∀ p, u ∉ (s.hand new t late).queue p := by
  unfold LSt.hand
  split
  · exact ⟨rfl, q⟩
  · split
    · exact ⟨rfl, q⟩
    · split
      · next p0 _ =>
        refine ⟨congrFun (one_tasks s new _) u, fun p => ?_⟩
        show u ∉ upd s.queue p0 (s.queue p0 ++ [t]) p
        simp only [upd]; split
        · next e => subst e; simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨q p, n⟩
        · exact q p
      · split <;> exact ⟨rfl, q⟩
      · exact ⟨rfl, q⟩

theorem hands_other (new : Bool) {late : Bool} {u : Tid} : ∀ (ts : List Tid) {s : LSt M L V}, u ∉ ts → (∀ p, u ∉ s.queue p) →
    (ts.foldl (fun s t => s.hand new t late) s).tasks u = s.tasks u ∧ ∀ p, u ∉ (ts.foldl (fun s t => s.hand new t late) s).queue p
  | [], _, _, q => ⟨rfl, q⟩
  | t :: ts, s, n, q => by
    have ⟨a, b⟩ := hand_other (s := s) (t := t) (u := u) new (late := late) (fun e => n (by rw [e]; exact List.mem_cons_self ..)) q
    have ⟨c, d⟩ := hands_other new (late := late) ts (s := s.hand new t late) (fun h => n (List.mem_cons_of_mem _ h)) b
    exact ⟨c.trans a, d⟩

theorem starts_other {u : Tid} : ∀ (n : Nat) {s : LSt M L V}, (∀ p, u ∉ s.queue p) → (starts.go n s).tasks u = s.tasks u ∧ ∀ p, u ∉ (starts.go n s).queue p
  | 0, s, q => ⟨congrFun (allLeave_tasks s) u, fun p => by show u ∉ s.allLeave.queue p; rw [allLeave_queue]; exact q p⟩
  | n + 1, s, q => by
    unfold starts.go
    split
    · exact ⟨rfl, q⟩
    · cases hf : s.first with
      | none => exact ⟨congrFun (allLeave_tasks s) u, fun p => by show u ∉ s.allLeave.queue p; rw [allLeave_queue]; exact q p⟩
      | some b =>
        obtain ⟨t, s1⟩ := b
        obtain ⟨p0, ts, _, e, rfl⟩ := first_is hf
        have nt : u ≠ t := fun h => q p0 (by rw [e, h]; exact List.mem_cons_self ..)
        have q1 : ∀ p, u ∉ ({ s with queue := upd s.queue p0 ts } : LSt M L V).queue p := fun p => by
          show u ∉ upd s.queue p0 ts p
          simp only [upd]; split
          · exact fun h => q p0 (by rw [e]; exact List.mem_cons_of_mem _ h)
          · exact q p
        dsimp only
        split
        · exact starts_other n q1
        · split
          · next s2 l h =>
            have ⟨a, b⟩ := starts_other (u := u) n (s := s2.add t l true false) fun p => by show u ∉ s2.queue p; rw [(begins_threads h).2.1]; exact q1 p
            have e0 : s2.tasks u = s.tasks u := begins_other (s := ({ s with queue := upd s.queue p0 ts } : LSt M L V)) h nt
            have e2 : (s2.add t l true false).tasks u = s.tasks u := e0
            exact ⟨a.trans e2, b⟩
          · exact ⟨rfl, q1⟩

theorem go_other {u : Tid} : ∀ (es : List Entry) {s : LSt M L V}, (∀ e ∈ es, u ∉ e.free) → (∀ p, u ∉ s.queue p) → (locked.go es s).tasks u = s.tasks u
  | [], _, _, _ => rfl
  | e :: es, s, n, q => by
    simp only [locked.go]
    have sq : ∀ p, u ∉ (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e).queue p := fun p => by
      have : (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e).queue = s.queue := by unfold spare one; split <;> (try split) <;> rfl
      rw [this]; exact q p
    have ⟨a1, b1⟩ := hands_other (({ s with line := es } : LSt M L V).none_ e.settle) (late := e.late) e.free (n e (List.mem_cons_self ..)) sq
    have ⟨a2, b2⟩ := starts_other (e.free.foldl (fun a t => a.hand (({ s with line := es } : LSt M L V).none_ e.settle) t e.late)
      (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e)).queued b1
    have w := works1_any (s := ({ s with line := es } : LSt M L V)) e
    rw [w]
    refine (go_other es (fun e' he => n e' (List.mem_cons_of_mem _ he)) b2).trans (a2.trans (a1.trans ?_))
    exact congrFun (spare_tasks _ _ _) u

/-- **Working the line off leaves a task alone that isn't in it, nor in the queue.** -/
theorem locked_other {u : Tid} (n : ¬ s.Has u) : s.locked.tasks u = s.tasks u :=
  go_other s.line (fun e he h => n (.inr ⟨e, he, h⟩)) fun p h => n (.inl ⟨p, h⟩)

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.split
#print axioms Tasks.LSt.locked_other
