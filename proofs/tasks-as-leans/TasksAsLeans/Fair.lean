import TasksAsLeans.Runs

/-!
# Official Lean's run is fair, too

`Both.fair`: whoever could go on again and again in it does so again and again.
-/

namespace Tasks
open LSt
variable {M L V : Type} {P : Prog M L V} {S : LSt M L V}

/-! ## What official Lean's state shows of a thread -/

theorem abs_thread {s : LSt M L V} (g : s.Inv P) {i : Thr} {h : LTh L} (hi : s.threads i = some h) : (s.abs P).threads i = s.locked.thread P h := by
  obtain ⟨loc, gg⟩ := g.good
  show (s.locked.threads i).bind _ = _
  rw [locked_thread gg hi]; rfl

/-- One that waits for nothing shows that. -/
theorem thread_free {s : LSt M L V} {h : LTh L} {H : Thread L} (e : s.thread P h = some H) (hw : h.waits = none) : H.frames = h.frames.filterMap LFr.abs := by
  unfold LSt.thread at e
  dsimp only at e
  split at e
  · cases e
  · rw [hw] at e; dsimp only at e; cases e; rfl

/-- One that shows that it waits has given up its place, or waits for good. -/
theorem thread_waits {s : LSt M L V} {h : LTh L} {H : Thread L} (e : s.thread P h = some H) (hw : H.waits.isSome = true) : (h.lends = true ∨ h.asked = true) ∧ H.told = h.told ∧ h.waits.isSome = true := by
  unfold LSt.thread at e
  dsimp only at e
  split at e
  · cases e
  · split at e
    · next ts c l below hws _ =>
      split at e
      · next q => cases e; exact ⟨by simpa using q, rfl, by rw [hws]; rfl⟩
      · split at e
        · split at e <;> (cases e; cases hw)
        · cases e; cases hw
    · cases e; cases hw

/-- One that waits and doesn't show it has given up no place and doesn't wait for good. -/
theorem thread_hides {s : LSt M L V} {h : LTh L} {H : Thread L} {T : Table L V} {i : Thr} (ok : ThreadOk P T i h) (e : s.thread P h = some H) (hw : h.waits.isSome = true) (hH : H.waits = none) :
    h.lends = false ∧ h.asked = false := by
  obtain ⟨ts, hw⟩ := Option.isSome_iff_exists.mp hw
  have w := ok.waits
  unfold WaitsOk at w; rw [hw] at w
  obtain ⟨c, l, fs, hf, _⟩ := w
  have ef : h.frames.filterMap LFr.abs = .runs c l :: fs.filterMap LFr.abs := by rw [hf]; rfl
  unfold LSt.thread at e
  simp only [ef, hw, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at e
  cases q : (h.lends || h.asked) with
  | true => simp only [q, ↓reduceIte] at e; cases e; cases hH
  | false => simpa using q

/-! ## Those who have been told get their places back -/

theorem gives_can {s : LSt M L V} (g : s.Inv P) {i : Thr} {h : LTh L} (hi : s.threads i = some h) (ht : h.told = true) (hl : h.lends = true) :
    (Line.moves P s .gives).isSome = true := by
  obtain ⟨loc, gg⟩ := g.good
  have il : i ≤ s.nextTask := Nat.le_of_not_lt fun q => by rw [gg.threads i q] at hi; cases hi
  have q : 0 < s.due := by
    unfold LSt.due LSt.count
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le il), by rw [hi]; simp [ht, hl]⟩)
  simp only [Line.moves]
  unfold Line.ends
  rw []; simp [q]

theorem gives_is_gives {s s1 : LSt M L V} (e : Line.moves P s .gives = some s1) : s1 = s.comeBack := by
  simp only [Line.moves] at e
  unfold Line.ends at e
  split at e
  · cases e; rfl
  · cases e

section
variable {ours : Run (LSt M L V) Line.Who S (Line.moves P)} {c : Chain (Official.moves P)}

/-- **No thread of official Lean's that could go on again and again rests for ever.** -/
theorem Both.no_rest (B : Both P ours c) (fair : ours.Fair) {i : Thr} {n0 : Nat} (rs : Rests c i n0) (can : ∀ n, ∃ k, n ≤ k ∧ c.Can (.thread i) k) : False := by
  obtain ⟨k3, h3, still⟩ := B.still fair rs (can n0)
  -- from there on slean's thread is as it is, but that it's told, or has its place back
  have frame : ∀ m, k3 ≤ m → Frame2 i (ours.at_ m) (ours.at_ (m + 1)) := fun m l => by
    have go := ours.goes m
    cases hw : ours.who m with
    | none => rw [hw] at go; have go : ours.at_ (m + 1) = ours.at_ m := go; rw [go]; exact Frame2.refl
    | some w => rw [hw] at go; exact moves_frame (B.inv m) (fun e => (still m l).2.1 (by rw [hw, e])) go
  have frames : ∀ m m', k3 ≤ m → m ≤ m' → Frame2 i (ours.at_ m) (ours.at_ m') := fun m m' l l' => by
    induction l' with
    | refl => exact Frame2.refl
    | step l' ih => exact ih.trans (frame _ (Nat.le_trans l l'))
  -- one that has been told hasn't its place, or it could go on
  have noPlace : ∀ m h, k3 ≤ m → (ours.at_ m).threads i = some h → h.waits.isSome = true → h.told = true → h.lends = true := fun m h l hi hw ht => by
    cases q : h.lends with
    | true => rfl
    | false => have := woken_can (B.inv m) hi hw ht q; rw [(still m l).2.2] at this; cases this
  obtain ⟨k, lk, l1, a, l2, e, q, p1, p2⟩ := can k3
  obtain ⟨H, hH⟩ := there_of_moves q
  have nk : n0 ≤ k := Nat.le_trans h3 lk
  have lk1 : k3 ≤ k + 1 := Nat.le_succ_of_le lk
  obtain ⟨L2, J2⟩ := B.rest rs nk e p2
  obtain ⟨h1, hi1⟩ := (still (k + 1) lk1).1
  obtain ⟨t1, eH1, tt⟩ := L2.thread H hH
  have him : (marked ours (k + 1)).threads i = some { h1 with asked := marks ours (k + 1) i } := by
    show wearTh _ i ((ours.at_ (k + 1)).threads i) = _; rw [hi1]; rfl
  have T1 := abs_thread (B.invW (k + 1)) him
  rw [← B.st, eH1] at T1
  cases hw : H.waits with
  | some ts =>
    -- it has been told, and hasn't its place
    have ht := step_told hH (by rw [hw]; rfl) q
    obtain ⟨_, told1, w1⟩ := thread_waits T1.symm (by show H.waits.isSome = true; rw [hw]; rfl)
    have told1 : h1.told = true := by have : t1 = h1.told := told1; rw [← this]; exact tt (by rw [hw]; rfl) ht
    have w1 : h1.waits.isSome = true := w1
    have all : ∀ m, k + 1 ≤ m → ∃ y, (ours.at_ m).threads i = some y ∧ y.told = true ∧ y.lends = true := fun m l => by
      obtain ⟨tb, lb, e1, a1, _⟩ := (frames (k + 1) m lk1 l).thread h1 hi1
      have tb1 := a1 told1
      exact ⟨_, e1, tb1, noPlace m _ (Nat.le_trans lk1 l) e1 w1 tb1⟩
    -- but then it gets it back
    obtain ⟨m, lm, em⟩ := fair .gives (fun n => by
      obtain ⟨y, hy, ty, ly⟩ := all (max n (k + 1)) (by omega)
      exact ⟨max n (k + 1), by omega, gives_can (B.inv _) hy ty ly⟩) (k + 1)
    have go := ours.goes m
    rw [em] at go
    have go := gives_is_gives (P := P) go
    obtain ⟨y, hy, ty, ly⟩ := all m lm
    obtain ⟨z, hz, tz, lz⟩ := all (m + 1) (Nat.le_succ_of_le lm)
    rw [go] at hz
    have hz : ((ours.at_ m).threads i).map _ = some z := hz
    rw [hy] at hz
    simp only [Option.map_some, ty, ↓reduceIte, Option.some.injEq] at hz
    rw [← hz] at lz; cases lz
  | none =>
    have R := step_reason hH hw q
    obtain ⟨loc1, gg1⟩ := (B.invW (k + 1)).good
    -- slean's waits for nothing, either
    have free : h1.waits = none := by
      cases w1 : h1.waits with
      | none => rfl
      | some ts =>
        exfalso
        have hid := thread_hides (gg1.thread i _ him) T1.symm (by show h1.waits.isSome = true; rw [w1]; rfl) hw
        have l0 : h1.lends = false := hid.1
        refine (marks_not ours).mp hid.2 fun m l => ?_
        obtain ⟨tb, lb, e1, a1, c1⟩ := (frames (k + 1) m lk1 l).thread h1 hi1
        have lb0 : lb = false := by
          rcases c1 with c1 | ⟨c1, _⟩
          · exact c1.trans l0
          · exact c1
        have ws : h1.waits.isSome = true := by rw [w1]; rfl
        refine ⟨_, e1, ws, lb0, ?_⟩
        cases tb with
        | false => rfl
        | true => have := noPlace m _ (Nat.le_trans lk1 l) e1 ws rfl; rw [show lb = true from this] at lb0; cases lb0
    have fr : H.frames = h1.frames.filterMap LFr.abs := thread_free (h := { h1 with asked := marks ours (k + 1) i }) (H := { H with told := t1 }) T1.symm free
    -- so it could go on at the end of the piece, or, if it's for the memory, at its beginning
    have at1 : ∀ m h, k3 ≤ m → (ours.at_ m).threads i = some h → h.waits = none → Reason P (h.frames.filterMap LFr.abs) (c.st m).mem (c.st m).tasks (Joined i (c.st m)) → False := fun m h l hi hw R => by
      rw [B.st] at R
      obtain ⟨m1, m2, _, m3⟩ := wear_abs (B.inv m) (B.invW m) (marks_there ours m) i
      unfold marked at R
      rw [m1, m2, m3] at R
      have := can_step (B.inv m) (B.unmarked m) hi hw R
      rw [(still m l).2.2] at this; cases this
    by_cases me : a.mem = (c.st (k + 1)).mem
    · exact at1 (k + 1) h1 lk1 hi1 free (by rw [← fr]; exact R.later L2.task J2 (.inl me.symm))
    · by_cases ma : ∃ c l gs f, H.frames = .runs c l :: gs ∧ P.act l = .mem f
      · -- the memory is that of the beginning
        have ab : a.mem = (c.st k).mem := by
          cases p2 with
          | nil => exact absurd rfl me
          | cons h t =>
            rcases (B.path k).mem_or (a, _) (by rw [e]; exact List.mem_append_right _ (List.mem_cons_self ..)) with q | q
            · exact q
            · exact absurd q me
        obtain ⟨c', l, gs, f, ef, ac⟩ := ma
        obtain ⟨h, hi⟩ := (still k lk).1
        obtain ⟨tb, lb, e1, _⟩ := (frames k (k + 1) lk (Nat.le_succ _)).thread h hi
        rw [hi1] at e1; cases e1
        refine at1 k h lk hi free ?_
        rw [← fr, ef]
        rw [ef] at R
        unfold Reason at R ⊢
        simp only [ac] at R ⊢
        rw [← ab]; exact R
      · exact at1 (k + 1) h1 lk1 hi1 free (by rw [← fr]; exact R.later L2.task J2 (.inr fun c l gs f e1 e2 => ma ⟨c, l, gs, f, e1, e2⟩))

/-- A worker whose `bind` waits comes back. -/
theorem Both.back_fair (B : Both P ours c) (fair : ours.Fair) {n0 : Nat} (can : ∀ n, ∃ k, n ≤ k ∧ c.Can .back k) : ∃ k, n0 ≤ k ∧ ∃ a, (a, Official.Who.back) ∈ c.l k := by
  refine Classical.byContradiction fun no => ?_
  have nb : ∀ k, n0 ≤ k → ∀ x ∈ c.l k, x.2 ≠ .back := fun k l x hx e => no ⟨k, l, x.1, by rw [← e]; exact hx⟩
  obtain ⟨k, lk, l1, a, l2, e, q, _, p2⟩ := can n0
  have pos : 0 < a.back := by
    simp only [Official.moves] at q
    unfold Official.returns at q
    split at q
    · next h => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    · cases q
  have first : 0 < (c.st (k + 1)).back := Nat.lt_of_lt_of_le pos (path_back p2 (fun x hx => (B.path k).calm x (by rw [e]; exact List.mem_append_right _ hx)) fun x hx => nb k lk x (by rw [e]; exact List.mem_append_right _ hx))
  have all : ∀ m, k + 1 ≤ m → 0 < (c.st m).back := fun m l => by
    induction l with
    | refl => exact first
    | step l ih => exact Nat.lt_of_lt_of_le ih (path_back (c.path _) (B.path _).calm (nb _ (by have := Nat.le_trans (Nat.le_succ_of_le lk) l; exact this)))
  obtain ⟨m, lm, em⟩ := fair .back (fun n => ⟨max n (k + 1), by omega, by
    have h := all (max n (k + 1)) (by omega)
    rw [B.st] at h
    unfold marked at h
    rw [(wear_abs (B.inv _) (B.invW _) (marks_there ours _) 0).2.2.1] at h
    have h : 0 < ((ours.at_ (max n (k + 1))).locked).back := h
    rw [locked_back] at h
    simp only [Line.moves]
    unfold Line.returns
    rw [ite_yes h]; rfl⟩) n0
  obtain ⟨a, ha⟩ := (B.tied m).back em
  exact no ⟨m, lm, a, ha⟩

/-- **Official Lean's run is fair.** -/
theorem Both.fair (B : Both P ours c) (fair : ours.Fair) : c.run.Fair := by
  refine c.fair fun w can n => ?_
  -- in the same piece
  have here : ∀ k, n ≤ k → (∃ a, (a, w) ∈ c.l k) → ∃ k, n ≤ k ∧ ∃ a, (a, w) ∈ c.l k := fun k l h => ⟨k, l, h⟩
  cases w with
  | thread i => exact Classical.byContradiction fun no => B.no_rest fair (n0 := n) (fun k l a h => no ⟨k, l, a, h⟩) can
  | looker =>
    obtain ⟨k, lk, l1, a, l2, e, q, _, p2⟩ := can n
    have h : a.lock = some .looker := by
      simp only [Official.moves] at q
      unfold Official.looks at q
      split at q
      · cases q
      · next h => exact Classical.not_not.mp h
    obtain ⟨x, hx, e2⟩ := path_lock p2 h (B.lock _)
    exact here k lk ⟨x.1, by rw [e, ← e2]; exact List.mem_append_right _ hx⟩
  | idle =>
    obtain ⟨k, lk, l1, a, l2, e, q, _, p2⟩ := can n
    have q : (Official.comes a).isSome = true := q
    cases p2 with
    | nil => rw [B.quiet] at q; cases q
    | @cons _ _ _ w _ h t =>
      have m : (a, w) ∈ c.l k := by rw [e]; exact List.mem_append_right _ (List.mem_cons_self ..)
      rcases (B.path k).quiet (a, w) m with q1 | q1
      · have q1 : w = .idle := q1
        rw [q1] at m; exact here k lk ⟨a, m⟩
      · have q1 : Official.comes a = none := q1
        rw [q1] at q; cases q
  | new =>
    obtain ⟨k, lk, l1, a, l2, e, q, _, p2⟩ := can n
    have h : 0 < a.starting := by
      simp only [Official.moves] at q
      unfold Official.arrives at q
      split at q
      · next h => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
      · cases q
    obtain ⟨x, hx, e2⟩ := path_starting p2 (fun x hx => (B.path k).calm x (by rw [e]; exact List.mem_append_right _ hx)) h (B.starting _)
    exact here k lk ⟨x.1, by rw [e, ← e2]; exact List.mem_append_right _ hx⟩
  | back => exact B.back_fair fair can

end
end Tasks

#print axioms Tasks.Both.fair
