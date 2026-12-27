import TasksAsLeans.AnyEnd

/-!
# The kinds of ends

`value_done`: a value is stored, by a task's end or for a promise; `dead_done`: a dead task's; `rest_done`: what an outer end had left goes on. Official Lean's own
first step is given (`mv`): it goes by the frame on top.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L}
  {φ : Tid → Option (Task L V) → Option (Task L V)} {fs : List (LFr L)} {t : Tid} {x : Task L V}

theorem Keeps.stack (k : Keeps s S) : ∀ {fs : List (LFr L)}, Stack s.tasks i fs → Stack S.tasks i fs := by
  have one : ∀ u, (s.tasks u).any (·.kind == .sync) = true → (S.tasks u).any (·.kind == .sync) = true := fun u e => by
    have q := congrArg (Option.map (·.kind)) (k u)
    cases h1 : s.tasks u <;> cases h2 : S.tasks u <;> simp_all [bare]
  intro fs
  induction fs with
  | nil => exact fun _ => trivial
  | cons f fs ih =>
    intro h
    cases f with
    | runs c l => cases c with
      | none => exact h
      | some u => exact ⟨h.1.elim (fun q => .inl ⟨one u q.1, q.2⟩) .inr, ih h.2⟩
    | looked u _ _ => exact ⟨h.1.elim (fun q => .inl ⟨one u q.1, q.2⟩) .inr, ih h.2⟩
    | adds u _ => exact ⟨h.1.elim (fun q => .inl ⟨one u q.1, q.2⟩) .inr, ih h.2⟩
    | hands _ => exact ih h
    | starts _ => exact h

/-- Official Lean's state `A` with the lock at `lk`, these tasks and the thread `i` at `F`. -/
def put1 (A : State M L V) (lk : Option Holder) (T : Table L V) (i : Thr) (F : List (Frame L)) (w : Bool) : State M L V :=
  { A with lock := lk, tasks := T, threads := upd A.threads i (if F.isEmpty then none else some { frames := F, worker := w }) }

/-- Official Lean's state with the thread `i` at `F`, where the others are as before. -/
theorem raw_on (F : List (Frame L)) (w : Bool) (lk : Option Holder) (same : ∀ j y, j ≠ i → S.threads j = some y → (S.then_ φ i none 0 0).thread P y = S.thread P y) :
    on ((S.then_ φ i none 0 0).raw P 0 none) i F w lk = put1 (S.raw P) lk (fun d => φ d (S.tasks d)) i F w := by
  simp only [on, raw, put1]
  congr 1; funext j
  simp only [upd]
  split
  · rfl
  · next n =>
    show ((S.then_ φ i none 0 0).threads j).bind _ = (S.threads j).bind _
    rw [then_other n]
    cases hj : S.threads j with
    | none => rfl
    | some y => exact same j y n hj

theorem tells_nobody (W : LSt M L V) (has : Tid → Bool) : W.tellBy (tellG has false false) = W := by
  have th : (W.tellBy (tellG has false false)).threads = W.threads := by
    funext j
    show (W.threads j).map _ = _
    cases W.threads j with
    | none => rfl
    | some h => simp [tellG]
  have ln : (W.tellBy (tellG has false false)).line = W.line := List.append_nil _
  have e : W.tellBy (tellG has false false) = { W with threads := (W.tellBy (tellG has false false)).threads, line := (W.tellBy (tellG has false false)).line } := rfl
  rw [e, th, ln]

theorem on_on (A : State M L V) (F F' : List (Frame L)) (w w' : Bool) (lk lk' : Option Holder) : on (on A i F w lk) i F' w' lk' = on A i F' w' lk' := by
  simp only [on]; congr 1; funext j; simp only [upd]; split <;> rfl

/-- What official Lean's state shows of a thread that doesn't wait. -/
theorem thread_noWait {fs : List (LFr L)} (hi : S.threads i = some h0) (hw : h0.waits = none) (hf : h0.frames = fs) (ne : (fs.filterMap LFr.abs).isEmpty = false) :
    (S.raw P).threads i = some { frames := fs.filterMap LFr.abs, worker := h0.worker } := by
  show (S.threads i).bind _ = _
  rw [hi]; subst hf
  simp only [Option.bind_some, LSt.thread, ne, Bool.false_eq_true, ↓reduceIte, hw]

/-- All of the facts on the state hold with the line worked off, too. -/
theorem begun_locked (bg : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none) : ∀ u ∈ running fs, ∃ x, s.locked.tasks u = some x ∧ x.code = none := fun u hu => by
  obtain ⟨x, hx, hc⟩ := bg u hu
  exact ⟨x, locked_begun s hx hc, hc⟩

theorem left_hands_ne (q : List Tid) : (Line.left (.hands q :: fs : List (LFr L))).1 ≠ [] := by
  show q :: _ ≠ []; simp

/-- **A value is stored,** and all that it sets free is handed on. -/
theorem value_done (g : s.Inv P) (hi : s.threads i = some h0) (hw : h0.waits = none) (hx : s.tasks t = some x) (hv : x.val = none) (hc : x.code = none) {v : V}
    (lo : leftOver h0.frames = leftOver fs) (ru : running h0.frames = t :: running fs ∨ (running h0.frames = running fs ∧ x.promise = true)) (st : Stack s.tasks i fs) (cal : ∀ f ∈ fs, f.calm = true)
    (bg : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none)
    (mv : ∀ S : LSt M L V, S.threads i = some h0 → S.tasks t = some x → Keeps s S →
      Official.moves P (S.raw P) (.thread i) = some (put1 (S.raw P) (some (.thread i)) (fun d => endTasks t x v d (S.tasks d)) i (.hands x.deps :: fs.filterMap LFr.abs) h0.worker))
    (na : ∀ s1, Line.end_ s i fs t (some v) = some s1 → s1.UnTold) : ∃ s1, Line.end_ s i fs t (some v) = some s1 ∧ Done P i s s1 := by
  have sl := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := id g
  obtain ⟨loc2, g2⟩ := gg.go s.line rfl
  have g2 : s.locked.GoodAt P [] loc2 := g2
  have kp := locked_keeps s
  have hi2 := locked_thread gg hi
  have hx2 := locked_begun s hx hc
  have hl : h0.lends = false := by have w := (gg.thread i h0 hi).waits; unfold WaitsOk at w; rw [hw] at w; exact w.1
  -- where `t` is: on this thread, or a promise's and nowhere
  have pl : ∀ {S : LSt M L V} {loc : Tid → Option Place}, S.GoodAt P [] loc → S.threads i = some h0 → S.tasks t = some x →
      (loc t = some (.runs i) ∧ running h0.frames = t :: running fs) ∨ (loc t = none ∧ running h0.frames = running fs ∧ x.promise = true) := fun g hi hx => by
    rcases ru with q | ⟨q, p⟩
    · exact .inl ⟨g.runs_there hi (by rw [q]; exact List.mem_cons_self ..), q⟩
    · right
      refine ⟨?_, q, p⟩
      rename_i S loc
      cases hloc : loc t with
      | none => rfl
      | some pl => obtain ⟨y, hy, _, p', _⟩ := g.task t pl hloc; rw [hx] at hy; cases hy; rw [p] at p'; cases p'
  have en : ∀ {S : LSt M L V} {loc : Tid → Option Place}, S.GoodAt P [] loc → S.threads i = some h0 → S.tasks t = some x → Ending S i t x h0 loc := fun g hi hx =>
    ⟨hx, hv, hc, (pl g hi hx).elim (fun q => .inl q.1) fun q => .inr ⟨q.1, q.2.2⟩, hi, hw, hl⟩
  have e1 := en gg hi hx
  have e2 := en g2 hi2 hx2
  have a1 := gg.startValue (fs := fs) e1 v lo ((pl gg hi hx).imp id fun q => ⟨q.1, q.2.1⟩) st cal bg
  have a2 := g2.startValue (fs := fs) e2 v lo ((pl g2 hi2 hx2).imp id fun q => ⟨q.1, q.2.1⟩) (kp.stack st) cal (begun_locked bg)
  have es := end_some (i := i) hx v fs
  rw [es] at na ⊢
  refine hands_done g (e1.fine gg v) a1 a2 (left_hands_ne _) (lk := some (.thread i)) (.inl rfl) ?_ na
  -- official Lean's own step
  have same : ∀ j y, j ≠ i → s.locked.threads j = some y → (s.locked.then_ (endTasks t x v) i none 0 0).thread P y = s.locked.thread P y := fun j y _ hj =>
    g2.sameThread (endTasks_later hx2 hc v) (fun u y hy hv => (congrArg (fun o => (endTasks t x v u o).bind (·.val)) hy).trans ((e2.fine g2 v).val u y hy hv)) hj
  have fr : (Line.left (.hands x.deps :: fs)).1.map Frame.hands ++ (Line.left (.hands x.deps :: fs)).2.filterMap LFr.abs = .hands x.deps :: fs.filterMap LFr.abs := by
    show Frame.hands x.deps :: ((Line.left fs).1.map .hands ++ (Line.left fs).2.filterMap LFr.abs) = _
    rw [← abs_left (_T := s.tasks)]
  unfold loops
  rw [fr, raw_on _ _ _ same]
  exact .one (w := .thread i) (mv _ hi2 hx2 kp) (.inr (sl.quiet g2.toShape (locked_line s))) (k := g2.calm i (by rw [hi2]; rfl))

/-- **What an outer end had left goes on,** with nothing stored. -/
theorem rest_done (g : s.Inv P) (hi : s.threads i = some h0) (hw : h0.waits = none) {q : List Tid} (hf : h0.frames = .hands q :: fs)
    (st : Stack s.tasks i fs) (cal : ∀ f ∈ fs, f.calm = true) (bg : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none)
    (na : ∀ s1, Line.end_ s i h0.frames 0 none = some s1 → s1.UnTold) : ∃ s1, Line.end_ s i h0.frames 0 none = some s1 ∧ Done P i s s1 := by
  have sl := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := id g
  obtain ⟨loc2, g2⟩ := gg.go s.line rfl
  have g2 : s.locked.GoodAt P [] loc2 := g2
  have kp := locked_keeps s
  have hi2 := locked_thread gg hi
  have hl : h0.lends = false := by have w := (gg.thread i h0 hi).waits; unfold WaitsOk at w; rw [hw] at w; exact w.1
  have sa : Stack s.tasks i h0.frames := by rw [hf]; exact st
  have ca : ∀ f ∈ h0.frames, f.calm = true := by rw [hf]; simpa [LFr.calm] using cal
  have ba : ∀ u ∈ running h0.frames, ∃ x, s.tasks u = some x ∧ x.code = none := by rw [hf]; exact bg
  have a1 := gg.startRest (fs := h0.frames) hi hl (gone := none) rfl rfl (fun _ e => by cases e) sa ca ba
  have a2 := g2.startRest (fs := h0.frames) hi2 hl (gone := none) rfl rfl (fun _ e => by cases e) (kp.stack sa) ca (begun_locked ba)
  have es := end_none (i := i) (s := s) 0 h0.frames
  rw [es] at na ⊢
  have qt := sl.quiet (P := P) g2.toShape (locked_line s)
  have same : ∀ j y, j ≠ i → s.locked.threads j = some y → (s.locked.then_ (fun _ y => y) i none 0 0).thread P y = s.locked.thread P y := fun j y _ hj =>
    g2.sameThread (same_later _) (fun u y hy _ => congrArg (fun o => Option.bind o (·.val)) hy) hj
  have fr : (Line.left h0.frames).1.map Frame.hands ++ (Line.left h0.frames).2.filterMap LFr.abs = h0.frames.filterMap LFr.abs := (abs_left (_T := s.tasks) _).symm
  have ne : (h0.frames.filterMap LFr.abs).isEmpty = false := by rw [hf]; rfl
  have ow := thread_noWait (P := P) hi2 hw rfl ne
  have whole : on ((s.locked.then_ (fun _ y => y) i none 0 0).raw P 0 none) i (h0.frames.filterMap LFr.abs) h0.worker none = s.locked.raw P := by
    rw [raw_on _ _ _ same]
    unfold put1
    rw [ne]
    have e : upd (s.locked.raw P).threads i (some { frames := h0.frames.filterMap LFr.abs, worker := h0.worker }) = (s.locked.raw P).threads := by
      funext j; simp only [upd]; split
      · next e => rw [e, ow]
      · rfl
    simp only [Bool.false_eq_true, ↓reduceIte, e]
    rfl
  refine hands_done g fine_id a1 a2 (by rw [hf]; exact left_hands_ne _) (lk := none) (.inr ⟨rfl, ?_⟩) ?_ na
  · -- no worker could come
    have h1 := on_on (i := i) ((s.locked.then_ (fun _ y => y) i none 0 0).raw P 0 none) (h0.frames.filterMap LFr.abs) [.hands []] h0.worker h0.worker none none
    rw [← h1, whole]
    have := comes_same (a := s.locked.raw P) (b := on (s.locked.raw P) i [.hands []] h0.worker none) rfl rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (fun j => ?_) fun j => ?_
    · rw [qt] at this; simpa using this
    · show (upd (s.locked.raw P).threads i (some ({ frames := [.hands []], worker := h0.worker } : Thread L)) j).any _ = _
      simp only [upd]
      split
      · next e => rw [e, ow]; rfl
      · rfl
    · show (upd (s.locked.raw P).threads i (some ({ frames := [.hands []], worker := h0.worker } : Thread L)) j).any _ = _
      simp only [upd]
      split
      · next e => rw [e, ow]; rfl
      · rfl
  · unfold loops
    rw [fr, whole]
    exact .refl

/-- **A dead task is over with its thread,** and what an outer end had left goes on, if there's something. -/
theorem dead_done (g : s.Inv P) (hi : s.threads i = some h0) (hw : h0.waits = none) (dead : (s.tasks t).any (·.dead) = true)
    (lo : leftOver h0.frames = leftOver fs) (ru : running h0.frames = t :: running fs) (st : Stack s.tasks i fs) (cal : ∀ f ∈ fs, f.calm = true) (bg : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none)
    (mv : ∀ S : LSt M L V, S.threads i = some h0 → (S.tasks t).any (·.dead) = true → Keeps s S →
      Official.moves P (S.raw P) (.thread i) = some (Official.finish (S.raw P) i (fs.filterMap LFr.abs)))
    (na : ∀ s1, Line.end_ s i fs t none = some s1 → s1.UnTold) : ∃ s1, Line.end_ s i fs t none = some s1 ∧ Done P i s s1 := by
  have sl := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := id g
  obtain ⟨loc2, g2⟩ := gg.go s.line rfl
  have g2 : s.locked.GoodAt P [] loc2 := g2
  have kp := locked_keeps s
  have hi2 := locked_thread gg hi
  have hl : h0.lends = false := by have w := (gg.thread i h0 hi).waits; unfold WaitsOk at w; rw [hw] at w; exact w.1
  have dead2 : (s.locked.tasks t).any (·.dead) = true := by
    have q := congrArg (Option.map (·.dead)) (kp t)
    cases h1 : s.tasks t <;> cases h2 : s.locked.tasks t <;> simp_all [bare]
  have line := locked_line s
  have qt := sl.quiet (P := P) g2.toShape line
  have a1 := gg.startRest (fs := fs) hi hl (gone := some t) lo ru (fun _ e => by cases e; exact dead) st cal bg
  have a2 := g2.startRest (fs := fs) hi2 hl (gone := some t) lo ru (fun _ e => by cases e; exact dead2) (kp.stack st) cal (begun_locked bg)
  have es := end_none (i := i) (s := s) t fs
  rw [es] at na ⊢
  have same : ∀ j y, j ≠ i → s.locked.threads j = some y → (s.locked.then_ (fun _ y => y) i none 0 0).thread P y = s.locked.thread P y := fun j y _ hj =>
    g2.sameThread (same_later _) (fun u y hy _ => congrArg (fun o => Option.bind o (·.val)) hy) hj
  -- (a frame that runs a task is one of official Lean's, too)
  have ne0 : (h0.frames.filterMap LFr.abs).isEmpty = false := by
    have ok := gg.thread i h0 hi
    have := abs_isEmpty ok.stack
    rw [this]; simpa [List.isEmpty_iff] using ok.more
  have wk : ((s.locked.raw P).threads i).any (·.worker) = h0.worker := by rw [thread_noWait (P := P) hi2 hw rfl ne0]; rfl
  by_cases ne : (Line.left fs).1 = []
  · -- nothing is left: a worker looks at the queue, and all others give the lock back
    have lf : (Line.left fs).2 = fs := by have := (left_is fs).1; rw [ne] at this; exact this.symm
    have up : Line.upTo s (Line.left fs).1 = ([], none) := by rw [ne]; rfl
    have hiw : s.isWorker i = h0.worker := by simp [isWorker, hi]
    have ⟨w1, w2⟩ := worker_split fs h0.worker
    have o1 := a1.over
    have o2 := a2.over
    rw [lf, ne] at o1 o2
    have ⟨iv, ab⟩ := finish_ours (now := []) (se := fs.isEmpty && h0.worker) g (all_hides fine_id hi hl fs []) o1 (fun u hu => by cases hu) (all_made gg hi fs) (fun u => kp.val u) false false
    have ours : s.handsOn (fun _ y => y) i fs = some ((s.tr (fun _ y => y) (at1 i (restOf fs h0.worker)) id (endEntry [] (fs.isEmpty && h0.worker)) 0 0).tells false |>.tellsEarly false) := by
      unfold handsOn
      rw [up]
      simp only [hiw, lf, ne, Line.through1]
      have q := goesAs_then s hi (fun _ y => y) fs (h0.worker && !(fs.isEmpty && h0.worker)) (endEntry [] (fs.isEmpty && h0.worker))
      rw [w2] at q
      exact congrArg (fun Y : LSt M L V => some ((Y.tells false).tellsEarly false)) q
    refine ⟨_, ours, ?_, iv, fun j n => .inl ((all_hides fine_id hi hl fs []).past_told gg n false false)⟩
    rw [ab, abs_raw]
    obtain ⟨loc3, gQ⟩ := o2
    have il : i ≤ s.locked.nextTask := Nat.le_of_not_lt fun q => by have := g2.threads i q; rw [hi2] at this; cases this
    have rd := gQ.toReady (se := fs.isEmpty && h0.worker) (then_line.trans line) (kp.stack st) then_own il w1 (all_made g2 hi2 fs)
    have df := dead_followed rd
    rw [tells_nobody]
    refine By.trans (b := rests ((s.locked.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).raw P 0 none) i (fs.filterMap LFr.abs) h0.worker) (.one ((mv _ hi2 dead2 kp).trans ?_) (.inr qt) (g2.calm i (by rw [hi2]; rfl))) df
    have e : rests ((s.locked.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).raw P 0 none) i (fs.filterMap LFr.abs) h0.worker =
        put1 (s.locked.raw P) (if (fs.filterMap LFr.abs).isEmpty && h0.worker then some .looker else none) (fun d => s.locked.tasks d) i (fs.filterMap LFr.abs) h0.worker := by
      rw [← raw_on (φ := fun _ y => y) (fs.filterMap LFr.abs) h0.worker _ same, on_then _ none (restOf fs h0.worker)]
      rfl
    rw [e]
    cases fs with
    | nil =>
      simp only [List.filterMap_nil, Official.finish, State.goes, put1, wk]
      cases h0.worker <;> rfl
    | cons f fs => cases f with
      | hands q => exact absurd ne (by show q :: _ ≠ []; simp)
      | runs c l =>
        simp only [List.filterMap_cons, LFr.abs, Official.finish, State.goes, State.frees, put1, wk]
        rfl
      | looked _ _ _ | adds _ _ | starts _ => have := cal _ (List.mem_cons_self ..); cases this
  · refine hands_done g fine_id a1 a2 ne (lk := some (.thread i)) (.inl rfl) ?_ na
    -- the thread stands in the loop again
    have fr : (Line.left fs).1.map Frame.hands ++ (Line.left fs).2.filterMap LFr.abs = fs.filterMap LFr.abs := (abs_left (_T := s.tasks) _).symm
    unfold loops
    rw [fr, raw_on _ _ _ same]
    refine .one (w := .thread i) (k := g2.calm i (by rw [hi2]; rfl)) ((mv _ hi2 dead2 kp).trans ?_) (.inr qt)
    cases fs with
    | nil => exact absurd rfl ne
    | cons f fs => cases f with
      | hands q =>
        simp only [List.filterMap_cons, LFr.abs, Official.finish, State.goes, State.holds, put1, wk]
        rfl
      | _ => exact absurd rfl ne

end Tasks.LSt

#print axioms Tasks.LSt.value_done
#print axioms Tasks.LSt.rest_done
#print axioms Tasks.LSt.dead_done
