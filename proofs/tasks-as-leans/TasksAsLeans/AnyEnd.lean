import TasksAsLeans.OnSync

/-!
# Every end: what's known where it begins

`hands_done`: all that's left is handed on, whatever the end is. `startValue`: a value is stored, a promise's among them; `startRest`: a dead task is over, or an
outer end goes on.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L}
  {φ : Tid → Option (Task L V) → Option (Task L V)} {fs : List (LFr L)} {t : Tid} {x : Task L V}

/-- Nobody who waits for good waits for one that has a value after `φ`. -/
def NoneTold (s : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) (i : Thr) : Prop :=
  ∀ j h, j ≠ i → s.threads j = some h → h.asked = true → h.waits.any (·.any fun u => ((φ u (s.tasks u)).bind (·.val)).isSome) = false

/-- Nobody who waits for good is told. (The marks are set so.) -/
def UnTold (s : LSt M L V) : Prop := ∀ j h, s.threads j = some h → h.asked = true → h.told = false

/-- Who waits for good has given up no place. -/
theorem GoodAt.asked_keeps {lim : List Tid} (g : s.GoodAt P lim loc) {j : Thr} {h : LTh L} (hj : s.threads j = some h) (hq : h.asked = true) : h.lends = false := by
  have w := (g.thread j h hj).waits
  unfold WaitsOk at w
  cases hw : h.waits with
  | none => rw [hw] at w; exact w.1
  | some ts =>
    rw [hw] at w
    obtain ⟨c, l, fs, _, _, ⟨u, k, _, _, p, _⟩ | ⟨_, p⟩⟩ := w
    · cases hl : h.lends with
      | false => rfl
      | true => have := (p hl).2; rw [hq] at this; cases this
    · exact p

/-- So he waits for none that has a value: all who gave up no place are told at once. -/
theorem noneTold_from {φ' : Tid → Option (Task L V) → Option (Task L V)} {h' : Option (LTh L)} {ext : List Entry} {b1 : Bool} (g : s.GoodAt P [] loc)
    (q : (((s.tr φ' (at1 i h') id ext 0 0).tells b1).tellsEarly true).UnTold) : s.NoneTold φ' i := fun j h nj hj hq => by
  rw [tells_is] at q
  have th : ((s.tr φ' (at1 i h') id ext 0 0).tellBy (tellG (s.tr φ' (at1 i h') id ext 0 0).has b1 true)).threads j = some { h with told := tellG (s.tr φ' (at1 i h') id ext 0 0).has b1 true h } := by
    show (at1 i h' j (s.threads j)).map _ = _
    unfold at1; rw [ite_no nj, hj]; rfl
  have q1 : tellG (s.tr φ' (at1 i h') id ext 0 0).has b1 true h = false := q j _ th hq
  have e2 : (s.tr φ' (at1 i h') id ext 0 0).has = fun u => ((φ' u (s.tasks u)).bind (·.val)).isSome := by
    funext u; rw [has_iff]; rfl
  rw [e2] at q1
  unfold tellG at q1
  rw [g.asked_keeps hj hq] at q1
  simp only [Bool.not_false, Bool.and_true, Bool.or_true, Bool.or_eq_false_iff] at q1
  exact q1.2

/-- **All that an end does,** whichever it is. `na`: nobody who waits for good is told by it. -/
theorem hands_done (g : s.Inv P) (f : s.Fine φ) (a : s.Start P φ i h0 fs) (a' : s.locked.Start P φ i h0 fs) (ne : (Line.left fs).1 ≠ [])
    {lk : Option Holder} (ml : Mine ((s.locked.then_ φ i none 0 0).raw P 0 none) i h0.worker lk)
    (first : Follows P (s.locked.raw P) (loops ((s.locked.then_ φ i none 0 0).raw P 0 none) i (Line.left fs).1 ((Line.left fs).2.filterMap LFr.abs) h0.worker lk))
    (na : ∀ s1, s.handsOn φ i fs = some s1 → s1.UnTold) : ∃ s1, s.handsOn φ i fs = some s1 ∧ Done P i s s1 := by
  rcases upTo_is (s := s) (Line.left fs).1 with ⟨up, ns⟩ | ⟨ls0, l1, t, q, ls', e, up, ns, ht⟩
  · exact onAll g f a a' ns up ne (mine_then _ none _ _ _ ml) (by unfold loops at *; rw [on_then _ _ none]; exact first)
  · refine onSync g f a a' e up ns ht (mine_then _ none _ _ _ ml) (by unfold loops at *; rw [on_then _ _ none]; exact first) ?_
    obtain ⟨_, _, x, d, c, hx, _, _, x3⟩ := a.divided e ((f.sync s (.refl s) t).trans ht)
    obtain ⟨loc, gg⟩ := g.good
    have nt := noneTold_from gg (na _ (handsOn_sync (i := i) up a.thread hx x3))
    intro j h nj hj hq
    have q1 := nt j h nj hj hq
    have e3 : (fun u => ((also1 φ t u (s.tasks u)).bind (·.val)).isSome) = fun u => ((φ u (s.tasks u)).bind (·.val)).isSome := by
      funext u; exact congrArg _ (starts1_val t u _)
    rw [e3] at q1
    exact q1

theorem fine_id : s.Fine (fun _ y => y) :=
  ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ k u => k.val u⟩

theorem endTasks_other (v : V) {u : Tid} (n : u ≠ t) (y : Task L V) : ∃ z, endTasks t x v u (some y) = some z ∧ z.kind = y.kind ∧ z.val = y.val ∧ z.dead = y.dead ∧ z.code = y.code ∧
    endTasks t x v u (some { y with code := none }) = some { z with code := none } := by
  simp only [endTasks, n, ↓reduceIte]; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem endTasks_own (v : V) (y : Option (Task L V)) : ∃ z, endTasks t x v t y = some z ∧ z.kind = x.kind ∧ z.val = some v ∧ z.dead = x.dead := by
  simp only [endTasks, ↓reduceIte]; split <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem Ending.fine (g : s.GoodAt P [] loc) (e : Ending s i t x h0 loc) (v : V) : s.Fine (endTasks t x v) := by
  have nt : ∀ u, s.Has u → u ≠ t := fun u hu q => e.notHas g (q ▸ hu)
  refine ⟨fun u hu => ?_, fun u hu y => ?_, fun u y => ?_, fun u y hy hv => ?_, fun S k u => ?_, fun S k u => ?_⟩
  · simp only [endTasks, nt u hu, ↓reduceIte]; split <;> rfl
  · obtain ⟨z, a1, a2, _, a4, a5, a6⟩ := endTasks_other (x := x) v (nt u hu) y
    exact ⟨z, a1, a2, a4, a5, a6⟩
  · by_cases q : u = t
    · subst q; obtain ⟨z, a1, _, a3, _⟩ := endTasks_own (t := u) (x := x) v (some y)
      obtain ⟨z', b1, _, b3, _⟩ := endTasks_own (t := u) (x := x) v (some { y with code := none })
      rw [a1, b1]; exact b3.trans a3.symm
    · obtain ⟨z, a1, _, _, _, _, a6⟩ := endTasks_other (x := x) v q y
      rw [a1, a6]; rfl
  · have q : u ≠ t := fun q => by subst q; rw [e.task] at hy; cases hy; rw [e.noVal] at hv; cases hv
    obtain ⟨z, a1, _, a3, _⟩ := endTasks_other (x := x) v q y
    rw [a1]; exact a3
  · by_cases q : u = t
    · subst q
      obtain ⟨z, a1, a2, _, a4⟩ := endTasks_own (t := u) (x := x) v (S.tasks u)
      have := k.isSync u
      rw [a1, this]; unfold isSync; rw [e.task]; simp [a2, a4]
    · cases hu : S.tasks u with
      | none =>
        have : endTasks t x v u none = none := by simp only [endTasks, q, ↓reduceIte]; split <;> rfl
        rw [this]; unfold isSync; rw [hu]
      | some y =>
        obtain ⟨z, a1, a2, _, a4, _⟩ := endTasks_other (x := x) v q y
        rw [a1]; unfold isSync; rw [hu]; simp [a2, a4]
  · by_cases q : u = t
    · subst q
      obtain ⟨z, a1, _, a3, _⟩ := endTasks_own (t := u) (x := x) v (S.tasks u)
      obtain ⟨z', b1, _, b3, _⟩ := endTasks_own (t := u) (x := x) v (s.tasks u)
      rw [a1, b1]; exact a3.trans b3.symm
    · have kv := k.val u
      cases hu : S.tasks u with
      | none =>
        rw [hu] at kv
        have z0 : endTasks t x v u none = none := by simp only [endTasks, q, ↓reduceIte]; split <;> rfl
        rw [z0]
        cases hs : s.tasks u with
        | none => rw [z0]
        | some y => obtain ⟨z, a1, _, a3, _⟩ := endTasks_other (x := x) v q y; rw [hs] at kv; rw [a1]; exact kv.trans a3.symm
      | some y =>
        obtain ⟨z, a1, _, a3, _⟩ := endTasks_other (x := x) v q y
        rw [hu] at kv
        rw [a1]
        cases hs : s.tasks u with
        | none =>
          have z0 : endTasks t x v u none = none := by simp only [endTasks, q, ↓reduceIte]; split <;> rfl
          rw [z0]; rw [hs] at kv; exact a3.trans kv
        | some y' => obtain ⟨z', b1, _, b3, _⟩ := endTasks_other (x := x) v q y'; rw [hs] at kv; rw [b1]; exact a3.trans (kv.trans b3.symm)

/-- **A value is stored:** `fs` is what the thread goes on with. -/
theorem GoodAt.startValue (g : S.GoodAt P [] loc) (e : Ending S i t x h0 loc) (v : V) (lo : leftOver h0.frames = leftOver fs)
    (ours : (loc t = some (.runs i) ∧ running h0.frames = t :: running fs) ∨ (loc t = none ∧ running h0.frames = running fs)) (st : Stack S.tasks i fs) (cal : ∀ f ∈ fs, f.calm = true)
    (bg : ∀ u ∈ running fs, ∃ x, S.tasks u = some x ∧ x.code = none) : S.Start P (endTasks t x v) i h0 (.hands x.deps :: fs) := by
  have la := endTasks_later e.task e.noCode v
  have g1 := g.valued e.thread e.task e.noVal e.noCode v (fs0 := .hands [] :: fs) lo ours st (by simpa [LFr.calm] using cal) bg
  have bl : ∀ u ∈ running (Line.left fs).2, ∃ x', endTasks t x v u (S.tasks u) = some x' ∧ x'.code = none := fun u hu => la.noCode (by simp) (bg u (by rw [left_runs]; exact hu))
  obtain ⟨loc1, g2⟩ := g1.split (h0 := { frames := .hands [] :: fs, worker := h0.worker }) then_own (fs := .hands [] :: (Line.left fs).2) (gone := none) (lim' := x.deps ++ (Line.left fs).1.flatten)
    (by show (x.deps ++ leftOver fs).Perm (x.deps ++ (Line.left fs).1.flatten ++ leftOver (Line.left fs).2); rw [left_leftOver, List.append_assoc])
    (by show running fs = running (Line.left fs).2; exact left_runs fs) (fun _ e => by cases e) (la.stack (Stack.left st)) (by simpa [LFr.calm] using left_calm cal) bl
  rw [then_then] at g2
  refine ⟨e.thread, e.lends, ⟨loc1, g2⟩, la.stack (Stack.left st), (left_calm cal : ∀ f ∈ (Line.left fs).2, f.calm = true), bl, fun u hu => ?_⟩
  rcases List.mem_append.mp (show u ∈ x.deps ++ (Line.left fs).1.flatten from hu) with h | h
  · exact g.own u _ ((g.mem (.dep t) u).mp (by simp [at_, depsOf, e.task, h])) (by simp)
  · have m : u ∈ leftOver h0.frames := by rw [lo, left_leftOver]; exact List.mem_append_left _ h
    exact g.own u _ ((g.mem (.left i) u).mp (by simp [at_, e.thread, m])) (by simp)

/-- **No value:** a dead task is over with the thread (`gone`), or nothing is. -/
theorem GoodAt.startRest (g : S.GoodAt P [] loc) (hi : S.threads i = some h0) (hl : h0.lends = false) {gone : Option Tid} (lo : leftOver h0.frames = leftOver fs)
    (ru : running h0.frames = gone.toList ++ running fs) (gd : ∀ t, gone = some t → (S.tasks t).any (·.dead) = true) (st : Stack S.tasks i fs) (cal : ∀ f ∈ fs, f.calm = true)
    (bg : ∀ u ∈ running fs, ∃ x, S.tasks u = some x ∧ x.code = none) : S.Start P (fun _ y => y) i h0 fs := by
  have bl : ∀ u ∈ running (Line.left fs).2, ∃ x', S.tasks u = some x' ∧ x'.code = none := fun u hu => bg u (by rw [left_runs]; exact hu)
  have g2 := g.regroup hi (fs := .hands [] :: (Line.left fs).2) (l := (Line.left fs).1.flatten) (gone := gone) (by rw [lo, left_leftOver]; rfl) (by rw [ru, left_runs]; rfl) gd (Stack.left st)
    (by simpa [LFr.calm] using left_calm cal) bl
  exact ⟨hi, hl, ⟨_, g2⟩, Stack.left st, left_calm cal, bl, fun u hu => by
    have m : u ∈ leftOver h0.frames := by rw [lo, left_leftOver]; exact List.mem_append_left _ hu
    exact g.own u _ ((g.mem (.left i) u).mp (by simp [at_, hi, m])) (by simp)⟩

end Tasks.LSt

#print axioms Tasks.LSt.hands_done
#print axioms Tasks.LSt.Ending.fine
#print axioms Tasks.LSt.GoodAt.startValue
#print axioms Tasks.LSt.GoodAt.startRest
