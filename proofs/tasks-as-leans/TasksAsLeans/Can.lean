import TasksAsLeans.Along

/-!
# Where official Lean's thread could go on, slean's can

`can_step`: a thread that waits for nothing can do its next step here if it can in the state of official Lean's.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 s2 : LSt M L V} {i j : Thr} {loc : Tid → Option Place} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

/-! ## With the line worked off -/

theorem locked_mem (s : LSt M L V) : s.locked.mem = s.mem := by
  have f : s.Fresh 0 := fun t x _ e => absurd e (Nat.succ_ne_zero _)
  have h := locked_own (m := fun _ => s.mem) (f := id) f
  have e : s.own (fun _ => s.mem) 0 id = s := by
    unfold own; congr 1; funext j; split <;> simp
  have h2 : ((s.own (fun _ => s.mem) 0 id).locked).mem = s.mem := by rw [h]; rfl
  rw [e] at h2; exact h2

theorem locked_zero (s : LSt M L V) : s.locked.threads 0 = s.threads 0 :=
  go_apart s.line (fun _ _ _ => Nat.succ_ne_zero _) fun _ _ _ _ => Nat.succ_ne_zero _

theorem thread_some {S : LSt M L V} {h : LTh L} (ok : ThreadOk P s.tasks i h) : (S.thread P h).isSome = true := by
  have n := ok.shows
  unfold LSt.thread
  dsimp only
  split
  · next e => exact absurd (List.isEmpty_iff.mp e) n
  · split
    · split
      · rfl
      · split
        · split <;> rfl
        · rfl
    · rfl

/-- A thread is there in official Lean's state if it's there with the line worked off. -/
theorem abs_isNone (g : s.Inv P) (j : Thr) : ((s.abs P).threads j).isNone = (s.locked.threads j).isNone := by
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨loc2, g2⟩ := gg.go s.line rfl
  have g2 : s.locked.GoodAt P [] loc2 := g2
  show ((s.locked.threads j).bind (s.locked.thread P)).isNone = _
  cases h : s.locked.threads j with
  | none => rfl
  | some y =>
    have := thread_some (S := s.locked) (g2.thread j y h)
    rw [Option.bind_some]
    cases q : s.locked.thread P y with
    | none => rw [q] at this; cases this
    | some _ => rfl

theorem abs_zero (g : s.Inv P) : ((s.abs P).threads 0).isNone = (s.threads 0).isNone := by rw [abs_isNone g, locked_zero]

/-! ## The next step -/

/-- A thread's own code goes on. -/
theorem code_can (g : s.Inv P) (u : s.Unmarked) (h : s.At i c l fs w) {m : M} (em : m = s.mem) {js : Bool}
    (ej : js = true → (decide (s.locked.made = 0) && decide (s.locked.back = 0) && (List.range (s.locked.nextTask + 1)).all fun j => j == i || (s.locked.threads j).isNone) = true)
    {gs : List (Frame L)} (R : Reason P (.runs c l :: gs) m s.tasks js) : (Line.step P s i).isSome = true := by
  subst em
  have hi : s.threads i = some { frames := .runs c l :: fs, worker := w } := h
  have na : ∀ s1, Line.step P s i = some s1 → s1.UnTold := fun s1 e => (moves_unmarked g u (w := .thread i) e).untold
  have some_ : (∃ s2, Line.step P s i = some s2 ∧ Done P i s s2) → (Line.step P s i).isSome = true := fun ⟨_, h1, _⟩ => by rw [h1]; rfl
  obtain ⟨o, E0⟩ : ∃ o, Line.step P s i = o := ⟨_, rfl⟩
  have E := E0
  unfold Line.step at E
  simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at E
  unfold Reason at R
  cases a : P.act l <;> simp only [a] at R E
  case mem f =>
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp R
    rw [E0, ← E, hq]; rfl
  case spawn kind code k => exact some_ (spawn_done g h a)
  case dep t1 kind code k =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp R
    cases hv : x.val with
    | none =>
      have hn : x.val.isNone = true := by rw [hv]; rfl
      rw [E0, ← E, hx]; simp only [Option.bind_some, hn, ↓reduceIte]; rfl
    | some v => exact some_ (dep_there_done g h a hx (by simp [hv]))
  case promise k => rw [E0, ← E]; rfl
  case resolve t v k =>
    cases hh : s.has t with
    | true => rw [E0, ← E]; simp only [R, hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    | false => exact some_ (resolve_done g h a R hh na)
  case peek t k => rw [E0, ← E]; rfl
  case wait t k =>
    rw [E0, ← E]
    split
    · rfl
    · split
      · rfl
      · rfl
  case waitAny ts k => rw [E0, ← E]; split <;> rfl
  case phase t k =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp R
    rw [E0, ← E]
    split
    · rfl
    · simp only [hx, Option.bind_some]
      split
      · rfl
      · have q := locked_keeps s t
        rw [hx] at q
        cases h2 : s.locked.tasks t with
        | none => rw [h2] at q; cases q
        | some x2 => rfl
  case cancel t k =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp R
    rw [E0, ← E, hx]; simp only [Option.bind_some]; split <;> rfl
  case canceled k => rw [E0, ← E]; rfl
  case drop t k =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp R
    cases hv : x.val with
    | some v => rw [E0, ← E, hx]; simp only [Option.bind_some, hv, Option.isSome_some, Bool.true_or, ↓reduceIte]; rfl
    | none =>
      cases hd : x.dead with
      | true => exact some_ (drop_dead g h a hx hd)
      | false => cases hc : x.code with
        | none => exact some_ (drop_begun g h a hx hv hd hc)
        | some q => exact some_ (drop_locked g h a hx hv hd (by simp [hc]))
  case ret v => cases c with
    | none => rw [E0, ← E]; rfl
    | some t => exact some_ (ends_done g h (.inl a) na)
  case retTask t1 => cases c with
    | none => cases R
    | some t => cases hv : (s.tasks t1).bind (·.val) with
      | none => rw [E0, ← E]; simp only [hv]; rfl
      | some v => exact some_ (ends_done g h (.inr ⟨t1, a, hv⟩) na)
  case shut k => rw [E0, ← E]; rfl
  case join k => rw [E0, ← E]; rw [ite_yes (ej R)]; rfl

/-- **Where official Lean's thread could go on, slean's can,** if it waits for nothing. -/
theorem can_step (g : s.Inv P) (u : s.Unmarked) {h : LTh L} (hi : s.threads i = some h) (hw : h.waits = none)
    (R : Reason P (h.frames.filterMap LFr.abs) (s.abs P).mem (s.abs P).tasks (Joined i (s.abs P))) : (Line.step P s i).isSome = true := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i h hi
  have ww := ok.waits; unfold WaitsOk at ww; rw [hw] at ww
  have na : ∀ s1, Line.step P s i = some s1 → s1.UnTold := fun s1 e => (moves_unmarked g u (w := .thread i) e).untold
  have some_ : (∃ s2, Line.step P s i = some s2 ∧ Done P i s s2) → (Line.step P s i).isSome = true := fun ⟨_, h1, _⟩ => by rw [h1]; rfl
  have back : ∀ t, ((s.abs P).tasks t).isSome = true → (s.tasks t).isSome = true := fun t q => by
    have k := locked_keeps s t
    cases h1 : s.tasks t with
    | some _ => rfl
    | none =>
      rw [h1] at k
      have q : (s.locked.tasks t).isSome = true := q
      cases h2 : s.locked.tasks t with
      | none => rw [h2] at q; cases q
      | some _ => rw [h2] at k; cases k
  cases hr : h.ready with
  | false =>
    unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, hw, Option.isNone_none, Bool.not_false, Bool.and_self, ↓reduceIte]; rfl
  | true =>
    cases hf : h.frames with
    | nil => exact absurd hf ok.more
    | cons f fs =>
      have st := ok.stack; rw [hf] at st
      cases f with
      | hands q => exact some_ (leftOver_done g hi hr hw hf na)
      | looked t t1 l =>
        obtain ⟨x, hx, _⟩ := gg.task t _ (gg.runs_there hi (by rw [hf]; exact List.mem_cons_self ..))
        cases hd : x.dead with
        | true => exact some_ (looked_dead g hi hr hw hf hx hd na)
        | false => exact some_ (looked_alive g hi hr hw hf hx hd)
      | starts t =>
        obtain ⟨x, hx, _⟩ := gg.task t _ (gg.runs_there hi (by rw [hf]; exact List.mem_cons_self ..))
        cases hd : x.dead with
        | true => exact some_ (starts_dead g hi hr hw hf hx hd na)
        | false => exact some_ (starts_alive g hi hr hw hf hx hd)
      | adds t t1 =>
        rw [hf] at R
        have R : ((s.abs P).tasks t1).isSome = true := R
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (back t1 R)
        cases hv : y.val with
        | none => exact some_ (adds_waits g hi hr hw hf hy hv)
        | some v =>
          have hh : s.has t1 = true := by unfold LSt.has; simp [hy, hv]
          cases sy : s.isSync t with
          | true => exact some_ (adds_sync g hi hr hw hf hh sy)
          | false => exact some_ (adds_late g hi hr hw hf hh sy)
      | runs c l =>
        have hh := plain_thread hw ww hr
        rw [hf] at hh R
        have at_ : s.At i c l fs h.worker := hi.trans (congrArg some hh)
        have R1 := R.later (a := s.abs P) (b := s.raw P) (jb := Joined i (s.abs P)) (fun t x hx => by
          have hx : s.locked.tasks t = some x := hx
          have k := locked_keeps s t
          rw [hx] at k
          cases h1 : s.tasks t with
          | none => rw [h1] at k; cases k
          | some z =>
            rw [h1] at k; simp only [Option.map_some, Option.some.injEq] at k
            exact ⟨z, h1, show (bare z).kind = (bare x).kind by rw [k], show (bare z).promise = (bare x).promise by rw [k]⟩) id (.inl (locked_mem s).symm)
        refine code_can g u at_ (m := (s.raw P).mem) rfl (fun q => ?_) R1
        unfold Joined Joins at q
        simp only [Bool.and_eq_true] at q ⊢
        obtain ⟨⟨⟨q1, q2⟩, q3⟩, _⟩ := q
        refine ⟨⟨?_, q2⟩, ?_⟩
        · have q1 : (s.locked.raw P).allLeft = true := q1
          unfold State.allLeft at q1
          simp only [Bool.and_eq_true] at q1
          exact q1.2
        · rw [List.all_eq_true] at q3 ⊢
          intro j hj
          have := q3 j hj
          rw [abs_isNone g] at this; exact this

/-! ## How often a thread's own steps may stay unseen -/

theorem rank_wear (A : Thr → Bool) : (s.wear A).rank P i = s.rank P i := by
  unfold rank
  show (wearTh A i (s.threads i)).elim 11 _ = _
  cases s.threads i <;> rfl

theorem rank_le10 {h : LTh L} (hi : s.threads i = some h) : s.rank P i ≤ 10 := by
  unfold rank; rw [hi, Option.elim_some]; unfold rankOf
  split
  · split <;> omega
  · split
    · split
      · split <;> omega
      · omega
    · omega

/-- Other threads' steps don't change it. -/
theorem rank_frame (g : s.Inv P) (f : Frame2 i s s1) {h : LTh L} (hi : s.threads i = some h) : s1.rank P i = s.rank P i := by
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨tb, lb, h1, _⟩ := f.thread h hi
  unfold rank
  rw [hi, h1]
  simp only [Option.elim_some]
  unfold rankOf
  dsimp only
  split
  · rfl
  · split
    · next c l fs hf =>
      have : s1.pool c = s.pool c := by
        cases c with
        | none => rfl
        | some t =>
          obtain ⟨x, hx, _⟩ := gg.task t _ (gg.runs_there hi (by rw [hf]; exact List.mem_cons_self ..))
          obtain ⟨x', hx', k⟩ := f.kind t x hx
          unfold LSt.pool LSt.kindOf; simp only [Option.bind_some, hx, hx', Option.map_some, k]
      rw [this]
    · rfl

end Tasks.LSt

#print axioms Tasks.LSt.abs_zero
#print axioms Tasks.LSt.can_step
#print axioms Tasks.LSt.rank_frame
