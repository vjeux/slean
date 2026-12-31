import TasksAsLeans.Ring

/-!
# What `Queue::claims` claims

`claims_is`: with the counts as official Lean has them, just as many as `Line.lean`'s `starts` lets begin, and the counts are official Lean's after it. `Counts.Closed.adds`: while the word is closed one addition to it does
what `Queue::claims` does. And `Counts.Free.atOnce`: so does what's done to the other word while that one is closed.
-/

namespace Tasks

/-- How many ends of a worker's task that is. -/
def How.end_ : How → Nat | .ends => 1 | _ => 0
/-- And how many of a worker's tasks begin to wait. -/
def How.wait : How → Nat | .waits => 1 | _ => 0

/-- **As many are claimed as are queued, as there are idle ones and as may run,** where the thread whose task has ended is one more of these. -/
theorem Counts.takes_is {Q A I R : Int} {o : Bool} (how : How) (hq : 0 ≤ Q) (ha : 0 ≤ A) (hi : 0 ≤ I) (h0 : o = true → how = .queues ∨ I = 0) {K G Y e : Int} (he : e = how.end_)
    (hY : Y = max (R + e) 0) (hK : K = if o then min (Q + A) (I + e) else min (min (Q + A) (I + e)) Y) (hG : G = min K A) :
    ((Counts.takes ⟨Q, A, I, R, o⟩ how).all : Int) = K ∧ (Counts.takes ⟨Q, A, I, R, o⟩ how).c.above = A - G ∧ (Counts.takes ⟨Q, A, I, R, o⟩ how).c.queued = Q - (K - G) ∧
      (Counts.takes ⟨Q, A, I, R, o⟩ how).c.isOver = o ∧ 0 ≤ (Counts.takes ⟨Q, A, I, R, o⟩ how).c.idle ∧
      (o = false → (Counts.takes ⟨Q, A, I, R, o⟩ how).c.idle = I + e - K ∧ (Counts.takes ⟨Q, A, I, R, o⟩ how).c.places = R + e - K) ∧
      (o = true → how ≠ .queues → (Counts.takes ⟨Q, A, I, R, o⟩ how).c.idle = 0) ∧ (o = true → how = .queues → (Counts.takes ⟨Q, A, I, R, o⟩ how).c.idle = I - K) ∧
      (how = .ends → ((Counts.takes ⟨Q, A, I, R, o⟩ how).own = none → K ≤ I) ∧ ((Counts.takes ⟨Q, A, I, R, o⟩ how).own ≠ none → 1 ≤ K)) := by
  unfold takes
  dsimp only
  -- how many others get
  obtain ⟨y, hy⟩ : ∃ y, y = max R 0 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = min (Q + A) I := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = if o then x else min x y := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = min b A := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = min (Q + A) (I + e) := ⟨_, rfl⟩
  rw [← hy, ← hx, ← hb, ← hf]
  rw [← hz] at hK
  have qf : 0 ≤ Q - (b - f) := by cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;> omega
  have none_ : ∀ (c : Counts), ({ c, first := f, more := b - f } : Claims).all = (f + (b - f)).toNat := fun c => rfl
  have some_ : ∀ (c : Counts) (u : Bool), ({ c, first := f, more := b - f, own := some u } : Claims).all = (f + (b - f)).toNat + 1 := fun c u => rfl
  have f0 : 0 ≤ f ∧ f ≤ b := by cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;> omega
  cases o with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_or] at hb hK ⊢
    have bi : b ≤ I := by omega
    cases how with
    | ends =>
      simp only [How.end_] at he
      simp only [↓reduceIte]
      split
      · next c1 =>
        have k1 : K = b + 1 := by omega
        split
        · next c2 =>
          have g1 : G = f + 1 := by omega
          dsimp only; rw [some_]
          clear hy hx hb hf hz hK hG hY qf h0 c1 c2
          exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun _ => ⟨by omega, by omega⟩, fun h => (by cases h), fun h => (by cases h), fun _ => ⟨fun h => (by cases h), fun _ => by omega⟩⟩
        · next c2 =>
          have g1 : G = f := by omega
          dsimp only; rw [some_]
          clear hy hx hb hf hz hK hG hY qf h0 c1 c2
          exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun _ => ⟨by omega, by omega⟩, fun h => (by cases h), fun h => (by cases h), fun _ => ⟨fun h => (by cases h), fun _ => by omega⟩⟩
      · next c1 =>
        have k1 : K = b := by omega
        have g1 : G = f := by omega
        dsimp only; rw [none_]
        clear hy hx hb hf hz hK hG hY qf h0 c1
        exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun _ => ⟨by omega, by omega⟩, fun h => (by cases h), fun h => (by cases h), fun _ => ⟨fun _ => by omega, fun h => absurd rfl h⟩⟩
    | queues | waits =>
      simp only [How.end_] at he
      simp only [reduceCtorEq, ↓reduceIte]
      have k1 : K = b := by omega
      have g1 : G = f := by omega
      rw [none_]
      clear hy hx hb hf hz hK hG hY qf h0
      exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun _ => ⟨by omega, by omega⟩, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  | true =>
    simp only [↓reduceIte, true_or, true_and] at hb hK ⊢
    have h0 := h0 rfl
    have bi : b ≤ I := by omega
    cases how with
    | ends =>
      have h0 : I = 0 := by simpa using h0
      simp only [How.end_] at he
      simp only [↓reduceIte]
      split
      · next c1 =>
        have k1 : K = b + 1 := by omega
        split
        · next c2 =>
          have g1 : G = f + 1 := by omega
          dsimp only; rw [some_]
          clear hy hx hb hf hz hK hG hY qf c1 c2
          exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun h => (by cases h), fun _ _ => by omega, fun _ h => (by cases h), fun _ => ⟨fun h => (by cases h), fun _ => by omega⟩⟩
        · next c2 =>
          have g1 : G = f := by omega
          dsimp only; rw [some_]
          clear hy hx hb hf hz hK hG hY qf c1 c2
          exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun h => (by cases h), fun _ _ => by omega, fun _ h => (by cases h), fun _ => ⟨fun h => (by cases h), fun _ => by omega⟩⟩
      · next c1 =>
        have k1 : K = b := by omega
        have g1 : G = f := by omega
        dsimp only; rw [none_]
        clear hy hx hb hf hz hK hG hY qf c1
        exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun h => (by cases h), fun _ _ => by omega, fun _ h => (by cases h), fun _ => ⟨fun _ => by omega, fun h => absurd rfl h⟩⟩
    | queues =>
      simp only [How.end_] at he
      simp only [reduceCtorEq, ↓reduceIte]
      have k1 : K = b := by omega
      have g1 : G = f := by omega
      rw [none_]
      clear hy hx hb hf hz hK hG hY qf h0
      exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun h => (by cases h), fun _ h => absurd rfl h, fun _ _ => by omega, fun h => (by cases h)⟩
    | waits =>
      have h0 : I = 0 := by simpa using h0
      simp only [How.end_] at he
      simp only [reduceCtorEq, ↓reduceIte]
      have k1 : K = b := by omega
      have g1 : G = f := by omega
      rw [none_]
      clear hy hx hb hf hz hK hG hY qf
      exact ⟨by omega, by omega, by omega, by first | trivial | rfl, by omega, fun h => (by cases h), fun _ _ => by omega, fun _ h => (by cases h), fun h => (by cases h)⟩

/-- How many workers official Lean has made after it: `made` are there, `W` of them have a task without the one that ends, `N` were queued, and with `most` there no more are made for those. -/
def madeBy (how : How) (over : Bool) (N made W most : Nat) : Nat :=
  if over then made else match how with
  | .waits => if made ≤ W then made + 1 else made
  | how => if made ≤ W + how.end_ then made + min N (most - made) else made

/-- The workers that are made. -/
theorem Counts.makes_is {Q A I R : Int} {o : Bool} {how : How} {N W B lent made max : Nat} (hw : W = B + lent) (hm : W + how.end_ ≤ made) (hi : I = made - W - how.end_)
    (hr : o = false → R = max - B - how.end_ - how.wait) (hn : how = .waits → N = 0) :
    Counts.makes ⟨Q, A, I, R, o⟩ N how = ⟨Q, A, madeBy how o N made W (max + lent) - W - how.end_, if how = .waits then R + 1 else R, o⟩ := by
  unfold makes madeBy
  cases o with
  | true => cases how <;> simp only [reduceCtorEq, ↓reduceIte, Bool.true_eq_false, and_false, hi]
  | false =>
    have hr := hr rfl
    cases how with
    | waits =>
      simp only [How.end_, How.wait] at *
      simp only [↓reduceIte, and_true, Bool.false_eq_true, Counts.mk.injEq, true_and]
      by_cases h : made ≤ W
      · have h1 : I = 0 := by omega
        have h2 : ¬ ((1 : Int) = 0) := by omega
        simp only [h, h1, h2, ↓reduceIte]; omega
      · have h1 : ¬ I = 0 := by omega
        simp only [h, h1, ↓reduceIte]; omega
    | queues =>
      have w0 : How.queues.wait = 0 := rfl
      by_cases h : I = 0
      · have h1 : made ≤ W + How.queues.end_ := by omega
        simp only [reduceCtorEq, ↓reduceIte, and_true, Bool.false_eq_true, Counts.mk.injEq, true_and, h, h1]; omega
      · have h1 : ¬ made ≤ W + How.queues.end_ := by omega
        simp only [reduceCtorEq, ↓reduceIte, and_true, Bool.false_eq_true, Counts.mk.injEq, true_and, h, h1]; omega
    | ends =>
      have w0 : How.ends.wait = 0 := rfl
      by_cases h : I = 0
      · have h1 : made ≤ W + How.ends.end_ := by omega
        simp only [reduceCtorEq, ↓reduceIte, and_true, Bool.false_eq_true, Counts.mk.injEq, true_and, h, h1]; omega
      · have h1 : ¬ made ≤ W + How.ends.end_ := by omega
        simp only [reduceCtorEq, ↓reduceIte, and_true, Bool.false_eq_true, Counts.mk.injEq, true_and, h, h1]; omega

-- (this version of Lean takes more than 200,000 heartbeats for it)
set_option maxHeartbeats 1000000 in
/-- **`Queue::claims` claims what official Lean's idle workers take.** `W` of them have a task and `B` compute, without the one that ends or begins to wait. -/
theorem Counts.claims_is {c : Counts} {how : How} {o : Bool} {N W B lent made max Q A : Nat} (hq : c.queued = Q) (ha : c.above = A) (hi : c.idle = made - W - how.end_) (ho : c.isOver = o)
    (hr : o = false → c.places = max - B - how.end_ - how.wait) (hw : W = B + lent) (hm : W + how.end_ ≤ made) (hn : how = .waits → N = 0) (h0 : o = true → how = .queues ∨ c.idle = 0) :
    ∃ n M : Nat, M = madeBy how o N made W (max + lent) ∧ (c.claims N how).all = n ∧ W + n ≤ M ∧ n ≤ Q + A ∧ (o = false → n = 0 ∨ B + n ≤ max) ∧
      (n < Q + A → n = M - W ∨ (o = false ∧ max ≤ B + n)) ∧ (c.claims N how).looks how = (decide (W + n < M) && (o || decide (B + n < max))) ∧
      (c.claims N how).c.above = ((A - min n A : Nat) : Int) ∧ (c.claims N how).c.queued = ((Q - (n - min n A) : Nat) : Int) ∧ (c.claims N how).c.isOver = o ∧
      (o = false → (c.claims N how).c.idle = M - W - n ∧ (c.claims N how).c.places = max - B - n) ∧ (o = true → how ≠ .queues → (c.claims N how).c.idle = 0) ∧
      (o = true → how = .queues → (c.claims N how).c.idle = M - W - n) := by
  obtain ⟨Q', A', I, R, o'⟩ := c
  simp only at hq ha hi ho hr h0
  subst hq ha ho
  obtain ⟨M, hM⟩ : ∃ M, M = madeBy how o' N made W (max + lent) := ⟨_, rfl⟩
  unfold claims
  rw [makes_is hw hm hi hr hn, ← hM]
  -- what's made
  have m1 : made ≤ M := by
    rw [hM]; unfold madeBy
    split
    · exact Nat.le_refl _
    · split <;> split <;> omega
  have m2 : o' = true → M = made := fun h => by rw [hM, h]; rfl
  obtain ⟨I2, hI⟩ : ∃ I2 : Int, I2 = M - W - how.end_ := ⟨_, rfl⟩
  obtain ⟨R2, hR⟩ : ∃ R2 : Int, R2 = if how = .waits then R + 1 else R := ⟨_, rfl⟩
  have hR' : o' = false → R2 = max - B - how.end_ := fun h => by
    have := hr h
    cases how <;> simp only [reduceCtorEq, ↓reduceIte, How.end_, How.wait] at hR this ⊢ <;> omega
  rw [← hI, ← hR]
  have h02 : o' = true → how = .queues ∨ I2 = 0 := fun h => (h0 h).imp id fun q => by rw [hI, m2 h]; omega
  have e1 : how.end_ ≤ 1 := by cases how <;> simp [How.end_]
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := takes_is (R := R2) (o := o') how (Int.natCast_nonneg Q) (Int.natCast_nonneg A) (show 0 ≤ I2 by omega) h02 (e := how.end_) rfl (Y := Max.max (R2 + how.end_) 0) rfl
    (K := if o' then min (Q + A) (I2 + how.end_) else min (min (Q + A) (I2 + how.end_)) (Max.max (R2 + how.end_) 0)) rfl (G := min (if o' then min (Q + A) (I2 + how.end_) else min (min (Q + A) (I2 + how.end_)) (Max.max (R2 + how.end_) 0)) A) rfl
  generalize hq : Counts.takes ⟨Q, A, I2, R2, o'⟩ how = q at *
  generalize hG : (min (if o' then min (Q + A) (I2 + how.end_) else min (min (Q + A) (I2 + how.end_)) (Max.max (R2 + how.end_) 0)) A : Int) = G at *
  generalize hK : (if o' then min (Q + A) (I2 + how.end_) else min (min (Q + A) (I2 + how.end_)) (Max.max (R2 + how.end_) 0) : Int) = K at *
  refine ⟨q.all, M, rfl, rfl, ?_⟩
  cases o' with
  | true =>
    simp only [↓reduceIte] at hK
    have m2 := m2 rfl
    have w1 : W + q.all ≤ M := by omega
    refine ⟨w1, by omega, fun h => (by cases h), fun h => .inl (by omega), ?_, by omega, by omega, t4, fun h => (by cases h), t7, fun a b => ?_⟩
    · unfold Claims.looks
      rw [t4]
      simp only [Bool.true_or, Bool.and_true]
      cases how with
      | queues =>
        rw [t8 rfl rfl]
        simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.or_false, How.end_] at *
        exact decide_eq_decide.mpr (by omega)
      | waits =>
        have z := t7 rfl (by simp)
        have z2 : I2 = 0 := by simpa using h02 rfl
        simp only [z, reduceCtorEq, decide_false, Bool.false_and, Bool.or_false, How.end_, Int.lt_irrefl] at *
        exact (decide_eq_false (by omega)).symm
      | ends =>
        have z := t7 rfl (by simp)
        have z2 : I2 = 0 := by simpa using h02 rfl
        obtain ⟨n1, n2⟩ := t9 rfl
        simp only [z, decide_true, Bool.true_and, How.end_, Int.lt_irrefl, decide_false, Bool.false_or] at *
        cases h : q.own with
        | none => have := n1 h; exact (decide_eq_true (by omega)).symm
        | some u => have := n2 (by rw [h]; simp); exact (decide_eq_false (by omega)).symm
    · rw [t8 a b, hI, b]; simp only [How.end_]; omega
  | false =>
    have hR2 := hR' rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hK
    obtain ⟨Z, hZ⟩ : ∃ Z : Int, Z = min ((Q : Int) + A) (I2 + how.end_) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : Int, Y = Max.max (R2 + how.end_) 0 := ⟨_, rfl⟩
    rw [← hZ, ← hY] at hK
    clear hR hR' hr h02 h0
    have z1 : (Z = Q + A ∧ Z ≤ I2 + how.end_) ∨ (Z = I2 + how.end_ ∧ Z ≤ Q + A) := by omega
    have y1 : (Y = R2 + how.end_ ∧ 0 ≤ Y) ∨ (Y = 0 ∧ R2 + how.end_ ≤ 0) := by omega
    have k1 : (K = Z ∧ K ≤ Y) ∨ (K = Y ∧ K ≤ Z) := by omega
    clear hZ hY hK
    have w1 : W + q.all ≤ M := by omega
    have st : q.all < Q + A → q.all = M - W ∨ max ≤ B + q.all := fun h => by omega
    refine ⟨w1, by omega, fun _ => by omega, fun h => (st h).imp id fun h => ⟨rfl, h⟩, ?_, by omega, by omega, t4, fun _ => ⟨by have := (t6 rfl).1; omega, by have := (t6 rfl).2; omega⟩, fun h => (by cases h), fun h => (by cases h)⟩
    unfold Claims.looks
    rw [t4, (t6 rfl).1, (t6 rfl).2]
    simp only [Bool.false_or]
    have or_ : (decide (0 < I2 + ↑how.end_ - K) || decide (how = .ends) && q.own.isNone) = decide (0 < I2 + ↑how.end_ - K) := by
      by_cases h : how = .ends
      · cases ho : q.own with
        | none =>
          have h1 := (t9 h).1 ho
          have h2 : how.end_ = 1 := by rw [h]; rfl
          rw [decide_eq_true (show 0 < I2 + ↑how.end_ - K by omega)]; rfl
        | some u => simp
      · simp [h]
    rw [or_]
    congr 1
    · exact decide_eq_decide.mpr (by omega)
    · exact decide_eq_decide.mpr (by omega)

/-! ### While the word is closed one number says who begins -/

/-- **When it's closed** (`Queue::closes`): no urgent one is queued, the process isn't at its end, and for each task that may still begin there's an idle worker. Nothing is queued then as long as one may begin
(`Right.closed`). -/
structure Counts.Closed (c : Counts) : Prop where
  above : c.above = 0
  isOver : c.isOver = false
  queued : 0 ≤ c.queued
  places : 0 ≤ c.places
  idle : c.places ≤ c.idle
  one : c.queued = 0 ∨ c.places = 0

/-- **The number** (`Word::over`): how many more tasks there are than may run. -/
def Counts.over (c : Counts) : Int := c.queued - c.places

/-- **What the counts are by the number `d`,** where the lock guards `c` since the word was closed (`Queue::opens`): so many are queued, or, below 0, so many may still begin, and who begins is idle no more. -/
def Counts.at_ (c : Counts) (d : Int) : Counts := { c with queued := max d 0, places := max (-d) 0, idle := c.idle + (max (-d) 0 - c.places) }

/-- They're the same as long as nobody adds anything, -/
theorem Counts.Closed.same {c : Counts} (h : c.Closed) : c.at_ c.over = c := by
  obtain ⟨Q, A, I, R, o⟩ := c
  obtain ⟨-, -, hq, hp, -, h0⟩ := h
  simp only at hq hp h0
  simp only [Counts.at_, over, Counts.mk.injEq, true_and, and_true]
  omega
/-- whatever is added to it, it's closed by the same rule, -/
theorem Counts.Closed.at_ {c : Counts} (h : c.Closed) (d : Int) : (c.at_ d).Closed ∧ (c.at_ d).over = d := by
  obtain ⟨ha, ho, hq, hp, hi, h0⟩ := h
  refine ⟨⟨ha, ho, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [Counts.at_, over] <;> omega
/-- and nobody can tell what the number was in between. -/
theorem Counts.at_at (c : Counts) (d d' : Int) : (c.at_ d).at_ d' = c.at_ d' := by
  simp only [at_, Counts.mk.injEq, true_and, and_true]
  omega
/-- How many run, for whoever asks without the queue's lock (`Queue::running`). -/
theorem Counts.runs (c : Counts) (most d : Int) : most - (c.at_ d).places = most + min d 0 := by simp only [at_]; omega

/-- And how many are queued or run (`Queue::tasks`, `Queue::busy`). -/
theorem Counts.tasks (c : Counts) (most d : Int) : (c.at_ d).queued + (most - (c.at_ d).places) = most + d := by simp only [at_]; omega

/-- **An addition to the closed word does what `Queue::claims` does** (`Queue::adds`). `n` are queued, `new` with the dead ones beside them, and the number is `d` before it. As many begin for others as the number was below 0; and a thread whose
task has ended has its next one if any is queued after that. No worker is made: where none is idle no more may run. -/
theorem Counts.Closed.adds {c : Counts} (h : c.Closed) (d : Int) (n new : Nat) {how : How} (hw : how ≠ .waits) :
    ({ c.at_ d with queued := (c.at_ d).queued + n } : Counts).claims new how =
      { c := c.at_ (d + (n - how.end_)), first := 0, more := min n (max (-d) 0), own := if how = .ends ∧ 0 < d + n then some false else none } := by
  obtain ⟨Q, A, I, R, o⟩ := c
  obtain ⟨ha, ho, -, -, hi, -⟩ := h
  simp only at ha ho hi
  subst ha ho
  -- (`q` are queued before it, and `r` may begin)
  obtain ⟨q, hq⟩ : ∃ q, q = max d 0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = max (-d) 0 := ⟨_, rfl⟩
  obtain ⟨i, hj⟩ : ∃ i, i = I + (r - R) := ⟨_, rfl⟩
  have made : Counts.makes ⟨q + n, 0, i, r, false⟩ new how = ⟨q + n, 0, i, r, false⟩ := by
    unfold makes
    simp only [hw, ↓reduceIte, Counts.mk.injEq, true_and, and_true]
    split
    · next h => omega
    · rfl
  simp only [Counts.at_, ← hq, ← hr, ← hj]
  unfold claims
  rw [made]
  unfold takes
  simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero, false_or]
  have b : min (min (q + ↑n) i) (max r 0) = min ↑n r := by omega
  have f : min (min (↑n : Int) r) 0 = 0 := by omega
  rw [b, f]
  cases how with
  | waits => exact absurd rfl hw
  | queues =>
    simp only [How.end_, reduceCtorEq, ↓reduceIte, false_and, Counts.mk.injEq, Claims.mk.injEq, Int.sub_zero, true_and, and_true]
    omega
  | ends =>
    simp only [How.end_, ↓reduceIte, true_and, Int.sub_zero, Int.lt_irrefl]
    split
    · next h =>
      have h1 : 0 < d + n := by omega
      simp only [h1, ↓reduceIte, Counts.mk.injEq, Claims.mk.injEq, true_and, and_true]
      omega
    · next h =>
      have h1 : ¬ 0 < d + n := by omega
      simp only [h1, ↓reduceIte, Counts.mk.injEq, Claims.mk.injEq, true_and, and_true]
      omega

/-! ### And while more may begin than are idle, two numbers in another word -/

/-- **When the other word is closed** (`Queue::free`): nothing is queued, and the process isn't at its end. (`Queue::closes` closes it where more may begin than are idle. That fewer are idle than may begin, or as many, is
all that stays so.) -/
structure Counts.Free (c : Counts) : Prop where
  above : c.above = 0
  queued : c.queued = 0
  isOver : c.isOver = false
  idle : 0 ≤ c.idle
  places : c.idle ≤ c.places

/-- **What `Queue::begins_at_once` makes of the two numbers:** how many may begin, and how many are idle. `n` is queued by itself, or none is and a worker's task has ended. (None: nothing is done, and it goes by the lock.) -/
def Counts.atOnce (places idle : Int) (n : Nat) (how : How) : Option (Int × Int) :=
  if 1 < n then none else
  if n = 0 then some (places + 1, idle + 1) else
  if how = .ends then if places = 0 ∨ 0 < idle then some (places, idle) else some (places, 1) else
  if places = 0 then none else some (places - 1, max (idle - 1) 0)

/-- **That's what `Queue::claims` does.** One that's queued has begun by it, and nothing else has: it's for others, or for the worker whose task ends, who takes it in either case (`Queue::hands`). And it goes by the lock only where two are queued at once,
or where none may begin. -/
theorem Counts.Free.atOnce {c : Counts} (h : c.Free) {n : Nat} {how : How} (hw : how ≠ .waits) (h0 : n = 0 → how = .ends) :
    (∀ {p i : Int}, Counts.atOnce c.places c.idle n how = some (p, i) →
      (({ c with queued := c.queued + n } : Counts).claims n how).c = { c with places := p, idle := i } ∧ (({ c with queued := c.queued + n } : Counts).claims n how).all = n ∧
        (({ c with queued := c.queued + n } : Counts).claims n how).c.Free) ∧
    (Counts.atOnce c.places c.idle n how = none ↔ 1 < n ∨ n = 1 ∧ how = .queues ∧ c.places = 0) := by
  obtain ⟨Q, A, I, R, o⟩ := c
  obtain ⟨ha, hq, ho, hi, hp⟩ := h
  simp only at ha hq ho hi hp
  subst ha hq ho
  have n01 : n = 0 ∨ n = 1 ∨ 1 < n := by omega
  refine ⟨fun {p i} e => ?_, ?_⟩
  · suffices k : ((⟨0 + n, 0, I, R, false⟩ : Counts).claims n how).c = ⟨0, 0, i, p, false⟩ ∧ ((⟨0 + n, 0, I, R, false⟩ : Counts).claims n how).all = n ∧ 0 ≤ i ∧ i ≤ p by
      refine ⟨k.1, k.2.1, ?_⟩
      show ((⟨0 + n, 0, I, R, false⟩ : Counts).claims n how).c.Free
      rw [k.1]; exact ⟨rfl, rfl, rfl, k.2.2.1, k.2.2.2⟩
    rcases n01 with rfl | rfl | n2
    · -- none is queued: the worker is idle now
      obtain rfl := h0 rfl
      simp only [Counts.atOnce, Nat.not_lt_zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have m : Counts.makes ⟨0 + (0 : Nat), 0, I, R, false⟩ (0 : Nat) .ends = ⟨0, 0, I, R, false⟩ := by
        simp only [Counts.makes, reduceCtorEq, ↓reduceIte, Counts.mk.injEq, true_and, and_true]
        exact ⟨by omega, by split <;> omega⟩
      unfold claims; rw [m]
      unfold takes Claims.all
      have b : min (min ((0 : Int) + 0) I) (max R 0) = 0 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, b, false_or]
      have : ¬ (0 < R - 0 + 1 ∧ 0 < (0 : Int) - min 0 0 + (0 - (0 - min 0 0))) := by omega
      simp only [this, ↓reduceIte, Counts.mk.injEq, Option.isSome_none, Bool.toNat_false, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
    · -- one is
      have m : Counts.makes ⟨0 + (1 : Nat), 0, I, R, false⟩ (1 : Nat) how = ⟨1, 0, if I = 0 ∧ 0 < R then 1 else I, R, false⟩ := by
        simp only [Counts.makes, hw, ↓reduceIte, Counts.mk.injEq, true_and, and_true]
        exact ⟨by omega, by split <;> split <;> omega⟩
      unfold claims; rw [m]
      obtain ⟨J, hJ⟩ : ∃ J, J = if I = 0 ∧ 0 < R then 1 else I := ⟨_, rfl⟩
      rw [← hJ]
      have j1 : I = 0 ∧ 0 < R ∧ J = 1 ∨ (I ≠ 0 ∨ ¬ 0 < R) ∧ J = I := by rw [hJ]; split <;> omega
      clear hJ m
      unfold takes Claims.all
      simp only [Bool.false_eq_true, ↓reduceIte, false_or, Int.add_zero]
      obtain ⟨b, hb⟩ : ∃ b, b = min (min 1 J) (max R 0) := ⟨_, rfl⟩
      rw [← hb]
      have f0 : min b 0 = 0 := by omega
      rw [f0]
      unfold Counts.atOnce at e
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.one_ne_zero] at e
      cases how with
      | waits => exact absurd rfl hw
      | queues =>
        simp only [reduceCtorEq, ↓reduceIte] at e ⊢
        split at e
        · cases e
        · next r0 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          simp only [Counts.mk.injEq, Option.isSome_none, Bool.toNat_false, and_true]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
      | ends =>
        simp only [↓reduceIte] at e ⊢
        have pi : p = R ∧ ((R = 0 ∨ 0 < I) ∧ i = I ∨ ¬ (R = 0 ∨ 0 < I) ∧ i = 1) := by
          split at e <;> simp only [Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;> simp_all
        obtain ⟨rfl, hi2⟩ := pi
        clear e
        split
        · next q =>
          have : ¬ (0 : Int) < 0 - 0 := by omega
          simp only [this, ↓reduceIte, Counts.mk.injEq, Option.isSome_some, Bool.toNat_true, and_true]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
        · next q =>
          simp only [Counts.mk.injEq, Option.isSome_none, Bool.toNat_false, and_true]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
    · exfalso; unfold Counts.atOnce at e; simp [n2] at e
  · unfold Counts.atOnce
    rcases n01 with rfl | rfl | n2
    · simp
    · cases how with
      | waits => exact absurd rfl hw
      | queues => simp
      | ends => simp; split <;> simp
    · simp [n2]

end Tasks

#print axioms Tasks.Counts.takes_is
#print axioms Tasks.Counts.claims_is
#print axioms Tasks.Counts.Closed.adds
#print axioms Tasks.Counts.Closed.same
#print axioms Tasks.Counts.Closed.at_
#print axioms Tasks.Counts.Free.atOnce
