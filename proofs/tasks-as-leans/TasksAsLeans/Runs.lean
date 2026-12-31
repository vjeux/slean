import TasksAsLeans.Can

/-!
# Official Lean's run beside slean's

`theirs`: for each step of slean's the piece of official Lean's run that it is. `Fair.lean` has that this run is fair if slean's is.
-/

namespace Tasks
open LSt
variable {M L V : Type} {P : Prog M L V} {S : LSt M L V}

/-- What a piece of official Lean's run has to do with the step of slean's that it's for. -/
structure Tied (P : Prog M L V) (s s1 : LSt M L V) (w : Option Line.Who) (l : List (State M L V × Official.Who)) : Prop where
  piece : Piece P (s.abs P) l (s1.abs P)
  thread : ∀ i, w = some (.thread i) → (∃ a, (a, Official.Who.thread i) ∈ l) ∨ s1.rank P i < s.rank P i
  back : w = some .back → ∃ a, (a, Official.Who.back) ∈ l

theorem Piece.nil {a : State M L V} : Piece P a [] a := ⟨.nil, by simp, by simp, [], [], rfl, by simp, by simp⟩

theorem Goes1.tied {s s1 : LSt M L V} {w : Option Line.Who} (h : Goes1 P s s1 w) : ∃ l, Tied P s s1 w l := by
  cases w with
  | none =>
    have h : s1 = s := h
    subst h
    exact ⟨[], .nil, (fun i e => by cases e), fun e => by cases e⟩
  | some w =>
    have h : Link P s s1 w := h
    cases w with
    | thread i =>
      rcases h with h | ⟨h, q⟩
      · obtain ⟨l, p, a, ha⟩ := h.piece
        exact ⟨l, p, (fun j e => by cases e; exact .inl ⟨a, ha⟩), fun e => by cases e⟩
      · exact ⟨[], (by rw [h]; exact .nil), (fun j e => by cases e; exact .inr q), fun e => by cases e⟩
    | back =>
      have h : By P .back (s.abs P) (s1.abs P) := h
      obtain ⟨l, p, a, ha⟩ := h.piece
      exact ⟨l, p, (fun j e => by cases e), fun _ => ⟨a, ha⟩⟩
    | line =>
      have h : s1.abs P = s.abs P := h
      exact ⟨[], (by rw [h]; exact .nil), (fun j e => by cases e), fun e => by cases e⟩
    | gives _ =>
      have h : Follows P (s.abs P) (s1.abs P) := h
      obtain ⟨l, p, _⟩ := h.piece
      exact ⟨l, p, (fun j e => by cases e), fun e => by cases e⟩

/-- slean's run and official Lean's, piece by step. -/
structure Both (P : Prog M L V) (ours : Run (LSt M L V) Line.Who S (Line.moves P)) (c : Chain (Official.moves P)) : Prop where
  st : ∀ k, c.st k = (marked ours k).abs P
  tied : ∀ k, Tied P (marked ours k) (marked ours (k + 1)) (ours.who k) (c.l k)
  inv : ∀ k, (ours.at_ k).Inv P
  unmarked : ∀ k, (ours.at_ k).Unmarked
  invW : ∀ k, (marked ours k).Inv P

/-- **Official Lean's run.** -/
theorem both (ours : Run (LSt M L V) Line.Who S (Line.moves P)) (g : S.Inv P) (u : S.Unmarked) (nw : ∀ j h, S.threads j = some h → h.waits = none) : ∃ c, Both P ours c := by
  have all := marked_all ours g u nw
  have t : ∀ k, ∃ l, Tied P (marked ours k) (marked ours (k + 1)) (ours.who k) l := fun k => by
    obtain ⟨a, c, d⟩ := all k
    exact (mark_step ours a c d).2.2.2.tied
  exact ⟨{ st := fun k => (marked ours k).abs P, l := fun k => (t k).choose, path := fun k => (t k).choose_spec.piece.path },
    fun _ => rfl, fun k => (t k).choose_spec, fun k => (all k).1, fun k => (all k).2.1, fun k => (all k).2.2⟩

theorem marks_there (ours : Run (LSt M L V) Line.Who S (Line.moves P)) (k : Nat) (t : Tid) (n : (ours.at_ k).threads (t + 1) = none) : marks ours k (t + 1) = false :=
  (marks_not ours).mpr fun fg => by obtain ⟨h, hh, _⟩ := fg k (Nat.le_refl _); rw [n] at hh; cases hh

/-- With the marks a state stands for the same one of official Lean's, but for threads. -/
theorem wear_abs {s : LSt M L V} (g : s.Inv P) {A : Thr → Bool} (gw : (s.wear A).Inv P) (hA : ∀ t, s.threads (t + 1) = none → A (t + 1) = false) (i : Thr) :
    ((s.wear A).abs P).mem = (s.abs P).mem ∧ ((s.wear A).abs P).tasks = (s.abs P).tasks ∧ ((s.wear A).abs P).back = (s.abs P).back ∧ Joined i ((s.wear A).abs P) = Joined i (s.abs P) := by
  obtain ⟨loc, gg⟩ := g.good
  have lk := wear_locked gg hA
  refine ⟨by show ((s.wear A).locked).mem = _; rw [lk]; rfl, by show ((s.wear A).locked).tasks = _; rw [lk]; rfl, by show ((s.wear A).locked).back = _; rw [lk]; rfl, ?_⟩
  have th : ∀ j, (((s.wear A).abs P).threads j).isNone = ((s.abs P).threads j).isNone := fun j => by
    rw [abs_isNone gw, abs_isNone g, lk]
    show (wearTh A j (s.locked.threads j)).isNone = _
    unfold wearTh; cases s.locked.threads j <;> rfl
  have fi : ((s.wear A).abs P).allLeft = (s.abs P).allLeft := by
    show (((s.wear A).locked).raw P).allLeft = (s.locked.raw P).allLeft
    rw [lk]
    rfl
  have bk : ((s.wear A).abs P).back = (s.abs P).back := by show ((s.wear A).locked).back = _; rw [lk]; rfl
  have nx : ((s.wear A).abs P).nextTask = (s.abs P).nextTask := by show ((s.wear A).locked).nextTask = _; rw [lk]; rfl
  unfold Joined Joins
  rw [fi, bk, nx]
  simp only [th]; rfl

section fairness
variable {ours : Run (LSt M L V) Line.Who S (Line.moves P)} {c : Chain (Official.moves P)}

/-- The thread `i` of official Lean's moves no more from `n0` on. -/
def Rests (c : Chain (Official.moves P)) (i : Thr) (n0 : Nat) : Prop := ∀ k, n0 ≤ k → ∀ a, (a, Official.Who.thread i) ∉ c.l k

theorem Both.quiet (B : Both P ours c) (k : Nat) : Official.comes (c.st k) = none := by
  rw [B.st, abs_raw]
  obtain ⟨loc, gg⟩ := (B.invW k).good
  obtain ⟨loc2, g2⟩ := gg.go _ rfl
  have g2 : ((marked ours k).locked).GoodAt P [] loc2 := g2
  exact ((B.invW k).locked).quiet g2.toShape (locked_line _)

theorem Both.lock (B : Both P ours c) (k : Nat) : (c.st k).lock = none := by rw [B.st]; rfl
theorem Both.starting (B : Both P ours c) (k : Nat) : (c.st k).starting = 0 := by rw [B.st]; rfl

theorem Both.path (B : Both P ours c) (k : Nat) : Piece P (c.st k) (c.l k) (c.st (k + 1)) := by rw [B.st, B.st]; exact (B.tied k).piece

/-- The rest of a piece, in which the thread `i` doesn't move. -/
theorem Both.rest (B : Both P ours c) {i : Thr} {n0 k : Nat} (rs : Rests c i n0) (h : n0 ≤ k) {l1 l2 : List (State M L V × Official.Who)} {a : State M L V} (e : c.l k = l1 ++ l2)
    (p : Path (Official.moves P) a l2 (c.st (k + 1))) : Later i a (c.st (k + 1)) ∧ (Joined i a = true → Joined i (c.st (k + 1)) = true) := by
  have cl : ∀ x ∈ l2, Calm P x.1 x.2 := fun x hx => (B.path k).calm x (by rw [e]; exact List.mem_append_right _ hx)
  have nt : ∀ x ∈ l2, x.2 ≠ .thread i := fun x hx q => rs k h x.1 (by rw [e, ← q]; exact List.mem_append_right _ hx)
  exact ⟨path_later p cl nt, path_joined p cl nt (B.lock _)⟩

/-- A step of slean's, while official Lean's thread `i` rests: slean's stays too, and the steps that it still does are numbered. -/
theorem Both.stays (B : Both P ours c) {i : Thr} {n0 k : Nat} (rs : Rests c i n0) (h : n0 ≤ k) {y : LTh L} (hy : (ours.at_ k).threads i = some y) :
    ((ours.at_ (k + 1)).threads i).isSome = true ∧ (ours.at_ (k + 1)).rank P i ≤ (ours.at_ k).rank P i ∧ (ours.who k = some (.thread i) → (ours.at_ (k + 1)).rank P i < (ours.at_ k).rank P i) := by
  have go := ours.goes k
  cases hw : ours.who k with
  | none => rw [hw] at go; have go : ours.at_ (k + 1) = ours.at_ k := go; rw [go, hy]; exact ⟨rfl, Nat.le_refl _, fun e => by cases e⟩
  | some w =>
    rw [hw] at go
    have go : Line.moves P (ours.at_ k) w = some (ours.at_ (k + 1)) := go
    by_cases e : w = .thread i
    · subst e
      have lt : (ours.at_ (k + 1)).rank P i < (ours.at_ k).rank P i := by
        rcases (B.tied k).thread i hw with ⟨a, ha⟩ | q
        · exact absurd ha (rs k h a)
        · unfold marked at q; rw [rank_wear, rank_wear] at q; exact q
      refine ⟨?_, Nat.le_of_lt lt, fun _ => lt⟩
      cases q : (ours.at_ (k + 1)).threads i with
      | some _ => rfl
      | none =>
        have : (ours.at_ (k + 1)).rank P i = 11 := by unfold rank; rw [q]; rfl
        have := rank_le10 (P := P) hy
        omega
    · have f := moves_frame (B.inv k) e go
      obtain ⟨tb, lb, h1, _⟩ := f.thread y hy
      refine ⟨by rw [h1]; rfl, Nat.le_of_eq (rank_frame (B.inv k) f hy), fun q => ?_⟩
      cases q; exact absurd rfl e

/-- Who can move is there. -/
theorem there_of_moves {a : State M L V} {i : Thr} (h : (Official.moves P a (.thread i)).isSome = true) : ∃ H, a.threads i = some H := by
  cases q : a.threads i with
  | some H => exact ⟨H, rfl⟩
  | none => simp only [Official.moves] at h; unfold Official.step at h; rw [q] at h; cases h

theorem first_one {p : Nat → Prop} {a : Nat} (h : ∃ m, a ≤ m ∧ p m) : ∃ m, a ≤ m ∧ p m ∧ ∀ k, a ≤ k → k < m → ¬ p k := by
  obtain ⟨m, l, hm⟩ := h
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases q : ∃ k, a ≤ k ∧ k < m ∧ p k
    · obtain ⟨k, k1, k2, k3⟩ := q; exact ih k k2 k1 k3
    · exact ⟨m, l, hm, fun k k1 k2 k3 => q ⟨k, k1, k2, k3⟩⟩

/-- **What stands in the line starts some day,** whatever is handed in meanwhile, and though the line may never be empty: each entry is worked off after those before it, and to those no
step of anybody else's makes a difference. -/
theorem Both.starts (B : Both P ours c) (fair : ours.Fair) {j : Thr} : ∀ (n a : Nat), n ≤ (ours.at_ a).line.length → ((worked n (ours.at_ a)).threads j).isSome = true →
    ∃ m, a ≤ m ∧ ((ours.at_ m).threads j).isSome = true
  | 0, a, _, h => ⟨a, Nat.le_refl _, h⟩
  | n + 1, a, l, h => Classical.byContradiction fun no => by
    have none_ : ∀ m, a ≤ m → ((ours.at_ m).threads j).isSome = false := fun m lm => by
      cases q : ((ours.at_ m).threads j).isSome with
      | false => rfl
      | true => exact (no ⟨m, lm, q⟩).elim
    -- until somebody works off the next one
    have keeps : ∀ m, a ≤ m → (∀ k, a ≤ k → k < m → ours.who k ≠ some .line) → n + 1 ≤ (ours.at_ m).line.length ∧ ((worked (n + 1) (ours.at_ m)).threads j).isSome = true := fun m lm => by
      induction lm with
      | refl => exact fun _ => ⟨l, h⟩
      | @step m lm ih =>
        intro nl
        obtain ⟨l1, h1⟩ := ih fun k k1 k2 => nl k k1 (Nat.lt_succ_of_lt k2)
        have go := ours.goes m
        cases hw : ours.who m with
        | none => rw [hw] at go; have go : ours.at_ (m + 1) = ours.at_ m := go; rw [go]; exact ⟨l1, h1⟩
        | some w =>
          rw [hw] at go
          have go : Line.moves P (ours.at_ m) w = some (ours.at_ (m + 1)) := go
          have nw : w ≠ .line := fun e => nl m lm (Nat.lt_succ_self _) (by rw [hw, e])
          have nj : w ≠ .thread j := fun e => by
            subst e
            have : ((ours.at_ m).threads j).isSome = true := by
              simp only [Line.moves] at go; unfold Line.step at go
              cases q : (ours.at_ m).threads j with
              | none => rw [q] at go; cases go
              | some _ => rfl
            rw [none_ m lm] at this; cases this
          rcases moves_passes (B.inv m) (B.unmarked m) nw nj go l1 h1 with q | q
          · exact q
          · rw [none_ (m + 1) (Nat.le_succ_of_le lm)] at q; cases q
    have some_ : ∃ m, a ≤ m ∧ ours.who m = some .line := Classical.byContradiction fun never => by
      have nl : ∀ k, a ≤ k → ours.who k ≠ some .line := fun k lk e => never ⟨k, lk, e⟩
      obtain ⟨m, lm, e⟩ := fair .line (fun x => ⟨max x a, by omega, by
        have q := (keeps (max x a) (by omega) fun k k1 _ => nl k k1).1
        simp only [Line.moves]; unfold Line.works
        cases hl : (ours.at_ (max x a)).line with
        | nil => rw [hl] at q; cases q
        | cons e es => rfl⟩) a
      exact never ⟨m, lm, e⟩
    obtain ⟨m, lm, hm, before⟩ := first_one some_
    obtain ⟨l1, h1⟩ := keeps m lm before
    have go := ours.goes m
    rw [hm] at go
    have go : Line.works (ours.at_ m) = some (ours.at_ (m + 1)) := go
    unfold Line.works at go
    cases hl : (ours.at_ m).line with
    | nil => rw [hl] at go; cases go
    | cons e es =>
      rw [hl] at go; simp only [Option.some.injEq] at go
      have h2 : ((worked n (ours.at_ (m + 1))).threads j).isSome = true := by rw [← go]; simpa only [worked, hl] using h1
      obtain ⟨k, lk, hk⟩ := Both.starts B fair n (m + 1) (by rw [← go, works1_line]; rw [hl] at l1; exact Nat.le_of_succ_le_succ l1) h2
      exact no ⟨k, by omega, hk⟩

/-- **From some step on slean's thread is there, moves no more, and can't.** -/
theorem Both.still (B : Both P ours c) (fair : ours.Fair) {i : Thr} {n0 : Nat} (rs : Rests c i n0) (can : ∃ k, n0 ≤ k ∧ c.Can (.thread i) k) :
    ∃ k3, n0 ≤ k3 ∧ ∀ m, k3 ≤ m → (∃ h, (ours.at_ m).threads i = some h) ∧ ours.who m ≠ some (.thread i) ∧ Line.step P (ours.at_ m) i = none := by
  obtain ⟨k0, h0, l1, a, l2, e, q, _, p2⟩ := can
  obtain ⟨H, hH⟩ := there_of_moves q
  obtain ⟨_, h1, _⟩ := (B.rest rs h0 e p2).1.thread H hH
  -- what's in the line by then starts it
  have t0 : (((ours.at_ (k0 + 1)).locked).threads i).isSome = true := by
    have q := abs_isNone (B.invW (k0 + 1)) i
    obtain ⟨loc, gg⟩ := (B.inv (k0 + 1)).good
    have lk : (marked ours (k0 + 1)).locked = ((ours.at_ (k0 + 1)).locked).wear (marks ours (k0 + 1)) := wear_locked gg (marks_there ours (k0 + 1))
    rw [← B.st, h1, lk] at q
    have q : (wearTh (marks ours (k0 + 1)) i (((ours.at_ (k0 + 1)).locked).threads i)).isNone = false := q.symm
    cases z : ((ours.at_ (k0 + 1)).locked).threads i with
    | none => rw [z] at q; cases q
    | some _ => rfl
  obtain ⟨k1, l01, t1⟩ := B.starts fair _ (k0 + 1) (Nat.le_refl _) (by rw [worked_all _ rfl]; exact t0)
  have n1 : n0 ≤ k1 := by omega
  -- so from there on
  have there : ∀ m, k1 ≤ m → ((ours.at_ m).threads i).isSome = true ∧ ∀ k, k1 ≤ k → k ≤ m → (ours.at_ m).rank P i ≤ (ours.at_ k).rank P i := fun m l => by
    induction l with
    | refl => exact ⟨t1, fun k l l' => by have : k = k1 := by omega
                                          rw [this]; exact Nat.le_refl _⟩
    | @step m l ih =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ih.1
      have s := B.stays rs (Nat.le_trans n1 l) hy
      refine ⟨s.1, fun k l1 l2 => ?_⟩
      by_cases e : k = m + 1
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_trans s.2.1 (ih.2 k l1 (by omega))
  -- it moves only a few times
  have few : ∀ R k, k1 ≤ k → (ours.at_ k).rank P i ≤ R → ∃ k2, k ≤ k2 ∧ ∀ m, k2 ≤ m → ours.who m ≠ some (.thread i) := fun R => by
    induction R with
    | zero =>
      intro k l h
      refine ⟨k, Nat.le_refl _, fun m lm e => ?_⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (there m (Nat.le_trans l lm)).1
      have s := (B.stays rs (Nat.le_trans n1 (Nat.le_trans l lm)) hy).2.2 e
      have := (there m (Nat.le_trans l lm)).2 k l lm
      omega
    | succ R ih =>
      intro k l h
      by_cases ex : ∃ m, k ≤ m ∧ ours.who m = some (.thread i)
      · obtain ⟨m, lm, e⟩ := ex
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (there m (Nat.le_trans l lm)).1
        have s := (B.stays rs (Nat.le_trans n1 (Nat.le_trans l lm)) hy).2.2 e
        have := (there m (Nat.le_trans l lm)).2 k l lm
        obtain ⟨k2, l2, h2⟩ := ih (m + 1) (by omega) (by omega)
        exact ⟨k2, by omega, h2⟩
      · exact ⟨k, Nat.le_refl _, fun m lm e => ex ⟨m, lm, e⟩⟩
  obtain ⟨k2, l12, no⟩ := few _ k1 (Nat.le_refl _) (Nat.le_refl _)
  -- and so it can't any more, from some step on
  have : ¬ ∀ n, ∃ m, n ≤ m ∧ (Line.moves P (ours.at_ m) (.thread i)).isSome = true := fun all => by
    obtain ⟨m, lm, e⟩ := fair (.thread i) all k2
    exact no m lm e
  obtain ⟨k3, hk3⟩ := Classical.not_forall.mp this
  refine ⟨max k2 k3, by omega, fun m lm => ⟨Option.isSome_iff_exists.mp (there m (by omega)).1, no m (by omega), ?_⟩⟩
  cases q : Line.step P (ours.at_ m) i with
  | none => rfl
  | some x => exact absurd ⟨m, by omega, by show (Line.step P (ours.at_ m) i).isSome = true; rw [q]; rfl⟩ hk3

end fairness
end Tasks

#print axioms Tasks.both
#print axioms Tasks.Both.starts
#print axioms Tasks.Both.still
