import TasksAsLeans.AddsSync

/-!
# A worker whose `bind` waits comes back for the lock

Whoever is idle comes before him, and then he does (`drain_back`). The tasks begin in the same order as if he had been idle from the start: who takes which one
makes no difference to a state.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V}

/-- One more comes back. -/
def less (s : LSt M L V) : LSt M L V := { s with back := s.back + 1 }

theorem less_withTask : s.less.withTask = s.withTask + 1 := by
  show s.count (·.worker) + (s.back + 1) + s.coming = s.count (·.worker) + s.back + s.coming + 1; omega

theorem less_shape (g : s.Shape P) : s.less.Shape P := g.of (.of_tasks rfl) rfl

theorem less_roomAt {k : Nat} (h : s.less.roomAt k = true) : s.roomAt k = true := by
  unfold roomAt at *
  have b : s.less.busy = s.busy + 1 := by
    show s.count (fun h => h.worker && !h.lends) + (s.back + 1) + s.coming + s.leaving = s.count (fun h => h.worker && !h.lends) + s.back + s.coming + s.leaving + 1; omega
  rw [b, show s.less.max = s.max from rfl, show s.less.shut = s.shut from rfl, show s.less.returning = s.returning from rfl] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact h.imp id fun h => by omega

theorem less_first : s.less.first = s.first.map fun (t, s) => (t, s.less) := by
  unfold LSt.first
  generalize [8, 7, 6, 5, 4, 3, 2, 1, 0] = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.findSome?_cons]
    rw [show s.less.queue = s.queue from rfl]
    cases s.queue p with
    | nil => exact ih
    | cons t ts => rfl

theorem less_begins {t : Tid} : s.less.begins t = (s.begins t).map fun (s, l) => (s.less, l) := by
  unfold LSt.begins
  rw [show s.less.tasks = s.tasks from rfl]
  cases hx : s.tasks t with
  | none => rfl
  | some x => cases h : x.code with
    | none => simp [h]
    | some c => simp only [Option.bind_eq_bind, Option.bind_some, h]; rfl

/-- **One comes back, and `k` others haven't had the lock yet:** official Lean goes on to where `starts` goes with him among the idle ones. -/
theorem drain_back : ∀ (n : Nat) (s : LSt M L V), s.queued ≤ n → s.Shape P → s.Queue → s.line = [] → ∀ k,
    (k + 1 ≤ s.made - s.withTask → Follows P (s.less.raw P k none) ((starts.go n s).raw P)) ∧
    (k + 2 ≤ s.made - s.withTask → Follows P (s.less.raw P k (some .looker)) ((starts.go n s).raw P)) := by
  -- he has the lock, where nobody idle could come
  have back : ∀ (n : Nat) (s : LSt M L V), s.queued ≤ n → s.Shape P → s.Queue → s.line = [] → ∀ k, k + 1 ≤ s.made - s.withTask → Official.comes (s.less.raw P k none) = none →
      Follows P (s.less.raw P k none) ((starts.go n s).raw P) := fun n s q g qu e k hk h => by
    refine .step .back (b := s.raw P k (some .looker)) ?_ (.inr h) ((drain n s q g qu e k).2 hk)
    simp only [Official.moves, Official.returns]
    have p2 : 0 < (s.less.raw P k none).back := Nat.succ_pos _
    simp only [show (s.less.raw P k none).lock = none from rfl, Option.isNone_none, p2, decide_true, Bool.and_self, ↓reduceIte]
    rfl
  -- as the process ends with nothing queued, all others leave before him
  have leave : ∀ (d n : Nat) (s : LSt M L V), s.made - s.withTask = d → s.queued ≤ n → s.Shape P → s.Queue → s.line = [] → s.first = none → s.shut = true → ∀ k,
      (k + 1 ≤ d → Follows P (s.less.raw P k none) (s.allLeave.raw P)) ∧ (k + 2 ≤ d → Follows P (s.less.raw P k (some .looker)) (s.allLeave.raw P)) := fun d => by
    induction d with
    | zero => exact fun n s _ _ _ _ _ _ _ k => ⟨fun hk => by omega, fun hk => by omega⟩
    | succ d ih =>
      intro n s hd q g qu e h sh
      let s' : LSt M L V := { s with made := s.made - 1 }
      have r1 : s'.allLeave = s.allLeave := by
        have e1 : s'.allLeave = { s with made := min (s.made - 1) s.withTask } := by unfold LSt.allLeave; rw [show s'.shut = s.shut from rfl, sh]; rfl
        have e2 : s.allLeave = { s with made := min s.made s.withTask } := by unfold LSt.allLeave; rw [sh]; rfl
        rw [e1, e2]; congr 1; omega
      have hl : s.less.first = none := first_none (a := s) rfl h
      have two : ∀ k, k + 2 ≤ d + 1 → Follows P (s.less.raw P k (some .looker)) (s.allLeave.raw P) := fun k hk =>
        .step (k := (show s.less.Queue from qu).calm) .looker (looks_leaves (less_shape g) e hl sh) (.inr (comes_locked rfl))
          (r1 ▸ (ih n s' (by show s.made - 1 - s.withTask = d; omega) q g qu e (first_none (a := s) rfl h) sh k).1 (by omega))
      refine fun k => ⟨fun hk => ?_, two k⟩
      have lm : s.less.made = s.made := rfl
      by_cases i : s.less.made - k - s.less.withTask = 0
      · have := back n s q g qu e k (by omega) (raw_quiet (less_shape g) e (.inl i))
        rw [starts_end h sh] at this; exact this
      · have i1 := i
        rw [less_withTask, lm] at i1
        refine .step .idle (b := s.less.raw P k (some .looker)) ?_ (.inl rfl) (two k (by omega))
        have i0 : (s.less.raw P k none).idle = s.less.made - k - s.less.withTask := raw_idle (less_shape g) e
        have c2 : (s.less.raw P k none).shut = true := sh
        have i2 : 0 < s.less.made - k - s.less.withTask := by omega
        have rm : s.less.roomAt k = true := by unfold roomAt; rw [show s.less.shut = s.shut from rfl, sh]; rfl
        simp only [Official.moves, Official.comes, i0, raw_room (less_shape g) (show s.less.line = [] from e), rm, c2]
        simp [raw, i2, sh, show s.less.shut = s.shut from rfl]
  intro n
  induction n with
  | zero =>
    intro s q g qu e k
    have h : s.first = none := by
      cases h : s.first with
      | none => rfl
      | some b => have := (first_rest (s' := b.2) (t := b.1) h).2.2.2.2.2; omega
    by_cases end_ : s.first = none ∧ s.shut = true
    · rw [starts_end end_.1 end_.2]; exact leave _ 0 s rfl q g qu e end_.1 end_.2 k
    have h' : s.less.first = none ∧ s.less.shut = false := ⟨by rw [less_first, h]; rfl, (goes_on end_ h).2⟩
    have A : k + 1 ≤ s.made - s.withTask → Follows P (s.less.raw P k none) ((starts.go 0 s).raw P) := fun hk => back 0 s q g qu e k hk (raw_quiet (less_shape g) e (.inr (.inr h')))
    exact ⟨A, fun hk => .step (k := (show s.less.Queue from qu).calm) .looker (looks_back (less_shape g) e (.inr h')) (.inr (comes_locked rfl)) (A (by omega))⟩
  | succ n ih =>
    intro s q g qu e k
    by_cases end_ : s.first = none ∧ s.shut = true
    · rw [starts_end end_.1 end_.2]; exact leave _ (n + 1) s rfl q g qu e end_.1 end_.2 k
    have on_ : s.less.first = none → s.less.first = none ∧ s.less.shut = false := fun h => ⟨h, (goes_on end_ (first_none (a := s.less) rfl h)).2⟩
    have gl := less_shape g
    have el : s.less.line = [] := e
    -- an idle one has the lock, and there's a place and a task
    have takes : k + 2 ≤ s.made - s.withTask → s.less.roomAt k = true → s.first.isSome = true → Follows P (s.less.raw P k (some .looker)) ((starts.go (n + 1) s).raw P) := fun hk hr hs => by
      unfold starts.go
      have hi : s.idle ≠ 0 := by unfold idle; omega
      have hr0 : s.room = true := by
        cases h : s.room with
        | true => rfl
        | false => have := less_roomAt hr; rw [roomAt_none h k] at this; cases this
      cases hf : s.first with
      | none => rw [hf] at hs; cases hs
      | some b =>
        obtain ⟨t, s1⟩ := b
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := first_rest hf
        have g1 := g.of (.of_tasks (first_tasks hf)) h1
        have w1 := withTask_eq h1 h3 h4 h5
        obtain ⟨qu1, nq, x, hx, hc⟩ := qu.first hf
        have hfl : s.less.first = some (t, s1.less) := by rw [less_first, hf]; rfl
        simp only [hi, hr0, Bool.not_true, decide_false, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
        cases hd : (s1.tasks t).any (·.dead) with
        | true =>
          simp only [↓reduceIte]
          refine .step (k := (show s.less.Queue from qu).calm) .looker (b := s1.less.raw P k (some .looker)) ?_ (.inr (comes_locked rfl)) ((ih s1 (by omega) g1 qu1 (h4.trans e) k).2 (by omega)) (first_there (i := 0) hf).2
          have hd' : ((s1.less.raw P k (some .looker)).tasks t).any (·.dead) = true := hd
          simp only [Official.moves, Official.looks, raw_room gl el, raw_first, hr, hfl, Option.map_some, hd']
          simp [raw]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hb : s1.begins t with
          | none =>
            have : x.code.isSome := hc (by simpa [hx] using hd)
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp this
            simp [begins, hx, hy] at hb
          | some b =>
            obtain ⟨s2, l⟩ := b
            obtain ⟨b1, b2, b3, b4, b5, b6⟩ := begins_threads hb
            have g2 := (g1.of (begins_keeps hb) b1).add t l true false
            have w2 : (s2.add t l true false).withTask ≤ s1.withTask + 1 := by
              rw [← withTask_eq b1 b4 b5 b6]
              have := count_add_le (s := s2) t l false (·.worker)
              unfold withTask coming; show _ + s2.back + _ ≤ _; simp only [LSt.add] at this ⊢; omega
            have hbl : s1.less.begins t = some (s2.less, l) := by rw [less_begins, hb]; rfl
            refine .step (k := (show s.less.Queue from qu).calm) .looker (b := (s2.add t l true false).less.raw P k none) ?_ (.inr (comes_locked rfl))
              ((ih (s2.add t l true false) (by show s2.queued ≤ n; unfold queued at h6 q ⊢; rw [b2]; omega) g2
                ((qu1.begins nq hb : s2.Queue).add (fun p => by rw [(begins_threads hb).2.1]; exact nq p) l true false) (b5.trans (h4.trans e)) k).1
                (by show k + 1 ≤ s2.made - _; omega))
              ((begins_there (i := 0) hb).2.trans (first_there (i := 0) hf).2)
            have hd' : ((s1.less.raw P k (some .looker)).tasks t).any (·.dead) = false := hd
            simp only [Official.moves, Official.looks, raw_room gl el, raw_first, hr, hfl, Option.map_some, hd', raw_begins, hbl]
            rw [show (s2.add t l true false).less = s2.less.add t l true false from rfl]
            simp [raw_add, State.frees]
            simp [raw, State.add]
    have A : k + 1 ≤ s.made - s.withTask → Follows P (s.less.raw P k none) ((starts.go (n + 1) s).raw P) := fun hk => by
      by_cases hi : s.less.made - k - s.less.withTask = 0 ∨ s.less.roomAt k = false ∨ s.less.first = none
      · exact back (n + 1) s q g qu e k hk (raw_quiet gl el (hi.imp id (·.imp id on_)))
      · have i1 : 0 < s.less.made - k - s.less.withTask := by omega
        have hr : s.less.roomAt k = true := by cases h : s.less.roomAt k with | true => rfl | false => exact absurd (.inr (.inl h)) hi
        have hs : s.less.first.isSome = true := by
          cases h : s.less.first with
          | some _ => rfl
          | none => exact absurd (.inr (.inr h)) hi
        have hs1 : s.first.isSome = true := by rw [less_first] at hs; cases h : s.first <;> simp_all
        have hs' : (s.less.raw P k none).first.isSome = true := by rw [raw_first]; cases h : s.less.first <;> simp_all
        have lm : s.less.made = s.made := rfl
        rw [less_withTask, lm] at i1
        refine .step .idle (b := s.less.raw P k (some .looker)) ?_ (.inl rfl) (takes (by omega) hr hs1)
        have i0 : (s.less.raw P k none).idle = s.less.made - k - s.less.withTask := raw_idle gl el
        have i2 : 0 < s.less.made - k - s.less.withTask := by rw [less_withTask, lm]; exact i1
        simp only [Official.moves, Official.comes, i0, raw_room gl el, hr, hs']
        simp [raw, i2]
    refine ⟨A, fun hk => ?_⟩
    by_cases h : s.less.roomAt k = true ∧ s.first.isSome = true
    · exact takes hk h.1 h.2
    · refine .step (k := (show s.less.Queue from qu).calm) .looker (looks_back gl el ?_) (.inr (comes_locked rfl)) (A (by omega))
      cases h1 : s.less.roomAt k with
      | false => exact .inl rfl
      | true =>
        cases h2 : s.first with
        | none => exact .inr (on_ (by rw [less_first, h2]; rfl))
        | some b => exact absurd ⟨h1, by rw [h2]; rfl⟩ h

end Tasks.LSt

#print axioms Tasks.LSt.drain_back
