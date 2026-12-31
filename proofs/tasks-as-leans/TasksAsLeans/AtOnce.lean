import TasksAsLeans.Hands

/-!
# What a step does while one number of the other word says who may begin

Where nothing is queued and more may begin than are idle, `Queue::begins_at_once` changes two numbers in one word and claims the very task that's queued, without a look into the queue. `Counts.Free.atOnce` (`Claims.lean`) says that the
numbers are those of `Queue::claims` then. Here's what that comes to for the tasks and the threads: `hands_itself`, for one task that's queued by itself or that an end sets free, and `hands_none`, for an end that sets none free.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s' S : LSt M L V} {loc : Tid → Option Place}

/-- Where none is to begin, only dead ones are let go of. -/
theorem draws_none (more : Bool) : ∀ (f : Nat) (s : LSt M L V), (s.draws more f 0).tasks = s.tasks ∧ (s.draws more f 0).threads = s.threads
  | 0, s => ⟨rfl, rfl⟩
  | f + 1, s => by
    unfold draws
    split
    · exact ⟨rfl, rfl⟩
    · cases h : s.first with
      | none => exact ⟨rfl, rfl⟩
      | some b =>
        obtain ⟨u, s1⟩ := b
        have t1 := (first_rest h).1
        have k1 : s1.tasks = s.tasks := by obtain ⟨p, ts, _, _, rfl⟩ := first_is h; rfl
        dsimp only
        split
        · have ih := draws_none more f s1; exact ⟨ih.1.trans k1, ih.2.trans t1⟩
        · simp

/-- **Where `t` is the only living one that's queued, it's `t` that begins,** and nothing else changes for any task or thread. So whoever has just queued it may claim it as it is, without a look into the queue (`Queue::begins_at_once`). -/
theorem draws_itself (more : Bool) {t : Tid} : ∀ (f : Nat) {s : LSt M L V}, s.queued ≤ f → s.Rows → (∀ p, p ≤ 8 → ∀ u ∈ s.queue p, s.lives u = true → u = t) → 0 < s.living 0 + s.urgent →
    ∃ x c, s.tasks t = some x ∧ x.code = some c ∧ (s.draws more f 1).tasks = upd s.tasks t (some { x with code := none }) ∧
      (s.draws more f 1).threads = upd s.threads (t + 1) (some { frames := [.runs (some t) (c.2 (c.1.bind fun f => (s.tasks f).bind (·.val)))], worker := true, ready := false })
  | 0, s, q, g, only, some_ => by
    cases h : s.first with
    | none => obtain ⟨a, b⟩ := none_living h; omega
    | some b => have := (first_rest (s' := b.2) (t := b.1) h).2.2.2.2.2; omega
  | f + 1, s, q, g, only, some_ => by
    unfold draws
    simp only [Nat.one_ne_zero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases h : s.first with
    | none => obtain ⟨a, b⟩ := none_living h; omega
    | some b =>
      obtain ⟨u, s1⟩ := b
      obtain ⟨r1, _, _, _, _, r6⟩ := first_rest h
      obtain ⟨p, ts, p8, hq, e1⟩ := first_is h
      have k1 : s1.tasks = s.tasks := by rw [e1]
      have sub : ∀ p', ∀ v ∈ s1.queue p', v ∈ s.queue p' := fun p' v hv => by
        rw [e1] at hv
        have hv : v ∈ upd s.queue p ts p' := hv
        simp only [upd] at hv
        split at hv
        · next e => rw [e, hq]; exact List.mem_cons_of_mem _ hv
        · exact hv
      obtain ⟨g1, _, _, _, x, hx, hc⟩ := g.first h
      dsimp only
      split
      · next hd =>
        have dl : s.lives u = false := by unfold lives; rw [← k1, hd]; rfl
        obtain ⟨l1, l2⟩ := first_dead h dl
        obtain ⟨x, c, a1, a2, a3, a4⟩ := draws_itself more f (s := s1) (by omega) g1 (fun p' h8 v hv lv => only p' h8 v (sub p' v hv) (by unfold lives at lv ⊢; rw [← k1]; exact lv)) (by omega)
        rw [k1] at a1 a3 a4
        rw [r1] at a4
        exact ⟨x, c, a1, a2, a3, a4⟩
      · next hd =>
        have dl : s.lives u = true := by unfold lives; rw [← k1]; simpa using hd
        obtain rfl : u = t := only p p8 u (by rw [hq]; exact List.mem_cons_self ..) dl
        obtain ⟨c, hcd⟩ := Option.isSome_iff_exists.mp (hc (by simpa [hx] using hd))
        have hb : s1.begins u = some (s1.setTask u { x with code := none }, c.2 (c.1.bind fun f => (s1.tasks f).bind (·.val))) := by simp [LSt.begins, hx, hcd]
        rw [hb]
        dsimp only
        obtain ⟨d1, d2⟩ := draws_none more f ((s1.setTask u { x with code := none }).add u (c.2 (c.1.bind fun f => (s1.tasks f).bind (·.val))) true false)
        refine ⟨x, c, by rw [← k1]; exact hx, hcd, ?_, ?_⟩
        · show (draws more f 0 _).tasks = _
          rw [d1]
          show upd s1.tasks u _ = _
          rw [k1]
        · show (draws more f 0 _).threads = _
          rw [d2]
          show upd s1.threads (u + 1) _ = _
          rw [r1, k1]

/-- None that lives is queued. -/
theorem none_there (h0 : s.living 0 = 0) (h1 : s.urgent = 0) : ∀ p, p ≤ 8 → ∀ u ∈ s.queue p, s.lives u = false := fun p h8 u hu => by
  have z : s.living p = 0 := by
    unfold urgent at h1
    have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  unfold living at z
  cases q : s.lives u with
  | false => rfl
  | true => exact absurd (List.countP_eq_zero.mp z u hu) (by simp [q])

/-- **What an end does while the other word is closed, if it sets nothing free:** its worker is idle, and one more may begin. -/
theorem hands_none {e : Entry} (he : e.free = []) (hs : e.settle = true) {c : Counts} (fr : c.Free) :
    (Ring.hands s c e).c = { c with places := c.places + 1, idle := c.idle + 1 } ∧ (Ring.hands s c e).s.tasks = s.tasks ∧ (Ring.hands s c e).s.threads = s.threads := by
  have q := (fr.atOnce (n := 0) (how := .ends) (by simp) (fun _ => rfl)).1 (p := c.places + 1) (i := c.idle + 1) rfl
  have c0 : ({ c with queued := c.queued + ((0 : Nat) : Int) } : Counts) = { c with queued := c.queued + ((0 : Nat) : Int), above := c.above + ((0 : Nat) : Int) } := by simp
  rw [c0] at q
  obtain ⟨q1, q2, _⟩ := q
  unfold Ring.hands
  rw [he, hs]
  simp only [Ring.among, List.countP_nil, ↓reduceIte, List.foldl_nil]
  obtain ⟨d1, d2⟩ := draws_none ((({ c with queued := c.queued + ((0 : Nat) : Int), above := c.above + ((0 : Nat) : Int) } : Counts).claims (0 : Nat) .ends).looks .ends) ({ s with line := [] } : LSt M L V).queued ({ s with line := [] } : LSt M L V)
  rw [q2]
  exact ⟨q1, d1, d2⟩

/-- **And what one does that queues `t` by itself, or sets it free and ends:** `t` has begun after that, and nothing else changes for anybody (`Queue::begins_at_once`, `Queue::hands`). -/
theorem hands_itself (g : s.GoodAt P [] loc) {e : Entry} {t : Tid} (h : s.line = [e]) (he : e.free = [t]) (hw : e.waits = false) (live : Ring.isOne s (fun p dead => p = 0 && !dead) t = true)
    {c : Counts} (r : Counted s c) (fr : c.Free) {p i : Int} (o : Counts.atOnce c.places c.idle 1 (if e.settle then .ends else .queues) = some (p, i)) :
    (Ring.hands s c e).c = { c with places := p, idle := i } ∧ ∃ x k, s.tasks t = some x ∧ x.code = some k ∧ (Ring.hands s c e).s.tasks = upd s.tasks t (some { x with code := none }) ∧
      (Ring.hands s c e).s.threads = upd s.threads (t + 1) (some { frames := [.runs (some t) (k.2 (k.1.bind fun f => (s.tasks f).bind (·.val)))], worker := true, ready := false }) := by
  obtain ⟨how, hhow⟩ : ∃ how : How, how = if e.settle then .ends else .queues := ⟨_, rfl⟩
  have nw : how ≠ .waits := by rw [hhow]; split <;> simp
  rw [← hhow] at o
  have q := (fr.atOnce (n := 1) nw (fun h => by cases h)).1 o
  have c1 : ({ c with queued := c.queued + ((1 : Nat) : Int) } : Counts) = { c with queued := c.queued + ((1 : Nat) : Int), above := c.above + ((0 : Nat) : Int) } := by simp
  rw [c1] at q
  obtain ⟨Q, hQ⟩ : ∃ Q : Claims, Q = ({ c with queued := c.queued + ((1 : Nat) : Int), above := c.above + ((0 : Nat) : Int) } : Counts).claims (1 : Nat) how := ⟨_, rfl⟩
  rw [← hQ] at q
  obtain ⟨q1, q2, _⟩ := q
  -- `t` is an ordinary one that lives
  obtain ⟨x, hx, hk, hd⟩ : ∃ x, s.tasks t = some x ∧ x.kind = .queued 0 ∧ x.dead = false := by
    unfold Ring.isOne at live
    cases hx : s.tasks t with
    | none => rw [hx] at live; cases live
    | some x =>
      rw [hx] at live
      simp only [Option.any_some] at live
      split at live
      · next p hk => simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at live; exact ⟨x, rfl, by rw [hk, live.1], live.2⟩
      · cases live
  have a1 : Ring.among s [t] (fun p dead => p = 0 && !dead) = 1 := by unfold Ring.among; rw [List.countP_singleton, live]; rfl
  have a2 : Ring.among s [t] (fun p dead => p ≠ 0 && p ≤ 8 && !dead) = 0 := by unfold Ring.among Ring.isOne; rw [List.countP_singleton, hx]; simp [hk]
  have a3 : Ring.among s [t] (fun _ dead => !dead || e.late) = 1 := by unfold Ring.among Ring.isOne; rw [List.countP_singleton, hx]; simp [hk, hd]
  -- the state with it in the queue
  obtain ⟨loc1, g1, ns⟩ := g.takes h
  have no : ∀ u ∈ e.free, s.threads (u + 1) = none := fun u hu => (g.has_thread (.inr ⟨e, by rw [h]; exact List.mem_cons_self .., hu⟩)).1
  obtain ⟨S, hS⟩ : ∃ S : LSt M L V, S = { s with line := [] } := ⟨_, rfl⟩
  rw [← hS, he] at g1
  have nd : ([t] : List Tid).Nodup := by simp
  have fs := hands_same e.late [t] (s := S) (fun u hu => by rw [hS]; exact no u (by rw [he]; exact hu)) nd
  obtain ⟨loc2, g2, _⟩ := g1.hands false [t] (late := e.late) fun u hu => by rw [hS]; exact ns u (by rw [he]; exact hu)
  have ln := hands_line false [t] S (late := e.late)
  simp only [List.foldl_cons, List.foldl_nil] at fs g2 ln
  obtain ⟨F, hF⟩ : ∃ F : LSt M L V, F = S.hand false t e.late := ⟨_, rfl⟩
  rw [← hF] at fs g2 ln
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fs
  have rows : F.Rows := ⟨g2.toQueue, fun p t ht => (g2.has_thread (.inl ⟨p, ht⟩)).2, ln.trans (by rw [hS])⟩
  have hSx : S.tasks t = some x := by rw [hS]; exact hx
  have eF : F = { S with queue := upd S.queue 0 (S.queue 0 ++ [t]) } := by
    rw [hF, hand_live hSx (.inl hd) hk]; rfl
  have l0 : S.living 0 = 0 ∧ S.urgent = 0 := by
    have e1 : S.living 0 = s.living 0 ∧ S.urgent = s.urgent := by rw [hS]; exact ⟨rfl, rfl⟩
    have := r.queued; have := r.above; rw [fr.queued] at *; rw [fr.above] at *; omega
  have only : ∀ p, p ≤ 8 → ∀ u ∈ F.queue p, F.lives u = true → u = t := fun p h8 u hu l => by
    rw [eF] at hu l
    have hu : u ∈ upd S.queue 0 (S.queue 0 ++ [t]) p := hu
    have l : S.lives u = true := l
    simp only [upd] at hu
    split at hu
    · rcases List.mem_append.mp hu with hu | hu
      · rw [none_there l0.1 l0.2 0 (by omega) u hu] at l; cases l
      · exact List.mem_singleton.mp hu
    · rw [none_there l0.1 l0.2 p h8 u hu] at l; cases l
  have am : ∀ q, Ring.among S [t] q = Ring.among s [t] q := fun q => by rw [hS]; rfl
  have some_ : 0 < F.living 0 + F.urgent := by rw [f8, am, a1]; omega
  -- the step, written out
  have wr : Ring.hands s c e = ⟨(F.draws (Q.looks how) F.queued Q.all).made_ (Q.c.idle.toNat + (F.draws (Q.looks how) F.queued Q.all).withTask), Q.c⟩ := by
    have : (if e.settle then How.ends else if e.waits then .waits else .queues) = how := by rw [hw, hhow]; simp
    unfold Ring.hands
    rw [he, a1, a2, a3, this, List.foldl_cons, List.foldl_nil, ← hS, ← hF, hQ]
  rw [q2] at wr
  obtain ⟨y, k, b1, b2, b3, b4⟩ := draws_itself (Q.looks how) F.queued (Nat.le_refl _) rows only some_
  have tF : F.tasks = s.tasks := by rw [f6, hS]
  have thF : F.threads = s.threads := by rw [eF, hS]
  rw [tF] at b1 b3 b4
  rw [thF] at b4
  rw [wr]
  exact ⟨q1, y, k, b1, b2, b3, b4⟩

end Tasks.LSt

#print axioms Tasks.LSt.draws_itself
#print axioms Tasks.LSt.hands_none
#print axioms Tasks.LSt.hands_itself
