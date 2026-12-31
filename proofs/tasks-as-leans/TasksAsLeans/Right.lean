import TasksAsLeans.Parts

/-!
# The ring's steps are the line's

`Right`: nothing is in the line, and the counts are those of the state. `moves_right`: that stays so, and what a step makes of a state is what a step of the line's makes of it, with its entry worked off at once.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 s2 S : LSt M L V} {i : Thr} {loc : Tid → Option Place} {ext : List Entry} {c : Counts} {b : Bool}

/-! ## What a step does to the counts -/

/-- One number is another one, in a list that may be longer. -/
theorem count_swap {f g : Nat → Bool} {i n : Nat} (hi : i < n) (h : ∀ j, j ≠ i → g j = f j) (hb : ∀ j, n ≤ j → g j = false) : ∀ m, n ≤ m →
    ((List.range m).filter g).length + (f i).toNat = ((List.range n).filter f).length + (g i).toNat
  | 0, nm => by omega
  | m + 1, nm => by
    by_cases e : n = m + 1
    · subst e
      have := count_set f i (g i) _ hi
      rw [← this]; congr 3; funext j; split
      · next e => rw [e]
      · next e => exact h j e
    · rw [List.range_succ, List.filter_append, List.length_append]
      have := count_swap hi h hb m (by omega)
      simp [hb m (by omega)]; exact this

/-- As many have a task, and as many compute. -/
theorem Own.counts (o : Own i s s1 ext) (g : s.GoodAt P [] loc) (il : i ≤ s.nextTask) : s1.withTask = s.withTask ∧ s1.busy = s.busy := by
  have key : ∀ p : LTh L → Bool, (∀ j, j ≠ i → (s1.threads j).any p = (s.threads j).any p) → s1.count p + ((s.threads i).any p).toNat = s.count p + ((s1.threads i).any p).toNat := fun p h =>
    count_swap (f := fun j => (s.threads j).any p) (g := fun j => (s1.threads j).any p) (i := i) (n := s.nextTask + 1) (Nat.lt_succ_of_le il) h
      (fun j hj => by
        have : j ≠ i := fun e => Nat.not_succ_le_self _ (Nat.le_trans hj (e ▸ il))
        show (s1.threads j).any p = false
        rw [h j this, g.threads j hj]; rfl) (s1.nextTask + 1) (Nat.succ_le_succ o.rest.2.2.2.2)
  have k1 := key (·.worker) fun j n => (o.others j n).1
  have k2 := key (fun h => h.worker && !h.lends) fun j n => (o.others j n).2.2
  have w := o.worker
  have b := o.busy
  unfold LSt.withTask LSt.busy
  omega

/-- The queue's tasks are there. -/
theorem GoodAt.queued_there (g : s.GoodAt P [] loc) (p : Nat) {t : Tid} (h : t ∈ s.queue p) : ∃ x, s.tasks t = some x ∧ x.val = none ∧ x.kind = .queued p := by
  obtain ⟨x, hx, hv, _, k, _⟩ := g.task t _ ((g.mem (.queue p) t).mp h)
  exact ⟨x, hx, hv, k⟩

theorem Counted.of (r : s.Counted c) (h1 : s1.living 0 = s.living 0 ∧ s1.urgent = s.urgent) (h2 : s1.withTask = s.withTask ∧ s1.busy = s.busy) (h3 : s1.made = s.made ∧ s1.max = s.max ∧ s1.shut = s.shut) :
    s1.Counted c := by
  obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2; obtain ⟨c1, c2, c3⟩ := h3
  exact ⟨by rw [a1]; exact r.queued, by rw [a2]; exact r.above, by rw [c1, b1]; exact r.idle, by rw [c2, c3, b2]; exact r.places, by rw [c3]; exact r.over⟩

/-- **A step that lets nobody die leaves the counts right.** -/
theorem Counted.after (r : s.Counted c) (o : Own i s s1 ext) (d : Dead s s1) (g : s.GoodAt P [] loc) (il : i ≤ s.nextTask) : s1.Counted c :=
  r.of (living_same (fun p => congrFun o.rest.1 p) fun p t ht => by
    obtain ⟨x, hx, _⟩ := g.queued_there p ht
    obtain ⟨y, hy, e⟩ := d t x hx
    unfold lives; rw [hx, hy]; simp [e]) (o.counts g il) ⟨o.rest.2.1, o.rest.2.2.1, o.rest.2.2.2.1⟩

/-- Without one of them that lived. -/
theorem countP_without {l : List Nat} (nd : l.Nodup) {t : Nat} {f g : Nat → Bool} (h : ∀ u ∈ l, u ≠ t → g u = f u) (gt : g t = false) (ft : f t = true) : l.countP g + (l.contains t).toNat = l.countP f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have ih := ih nd fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.countP_cons, List.countP_cons, List.contains_cons]
    by_cases e : a = t
    · subst e
      have : l.contains a = false := by simpa using na
      rw [this] at ih
      simp only [gt, ft, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or, Bool.toNat_true, Bool.toNat_false] at ih ⊢
      omega
    · have : (t == a) = false := by simpa using fun h => e h.symm
      rw [this, h a (List.mem_cons_self ..) e, Bool.false_or]
      omega

/-- **One that's dropped counts no more if it was queued.** -/
theorem Counted.drops (r : s.Counted c) (g : s.GoodAt P [] loc) (il : i ≤ s.nextTask) {t : Tid} {x : Task L V} (hx : s.tasks t = some x) (hd : x.dead = false) (o : Own i s s1 [])
    (e : s1.tasks = fun d => dies t x d (s.tasks d)) : s1.Counted (Ring.kills s c t) := by
  have cn := o.counts g il
  -- its row
  have lv : ∀ p, ∀ u ∈ s.queue p, u ≠ t → s1.lives u = s.lives u := fun p u hu n => by
    obtain ⟨y, hy, _⟩ := g.queued_there p hu
    have nd : x.deps.contains u = false := by
      cases q : x.deps.contains u with
      | false => rfl
      | true =>
        have m : u ∈ s.at_ [] (.dep t) := by show u ∈ s.depsOf t; unfold LSt.depsOf; rw [hx]; simpa using q
        have := ((g.mem _ u).mp m).symm.trans ((g.mem (.queue p) u).mp hu)
        cases this
    unfold lives; rw [e]
    show (!(dies t x u (s.tasks u)).any _) = _
    unfold dies; rw [nd]; simp [n, hy]
  have lt : s1.lives t = false := by
    unfold lives; rw [e]
    show (!(dies t x t (s.tasks t)).any _) = _
    obtain ⟨z, hz, _, _, _, q | q⟩ := dies_is hx t hx
    · exact absurd rfl q.1
    · rw [hx, hz]; simp [q.1]
  have ll : s.lives t = true := by unfold lives; rw [hx]; simp [hd]
  have row : ∀ p, s1.living p + ((s.queue p).contains t).toNat = s.living p := fun p => by
    unfold living; rw [o.rest.1]
    exact countP_without (g.nodup (.queue p)) (lv p) lt ll
  have only : ∀ p, (s.queue p).contains t = true → x.kind = .queued p := fun p h => by
    obtain ⟨y, hy, _, q⟩ := g.queued_there p (by simpa using h)
    rw [hx] at hy; cases hy; exact q
  have rst : s1.made = s.made ∧ s1.max = s.max ∧ s1.shut = s.shut := ⟨o.rest.2.1, o.rest.2.2.1, o.rest.2.2.2.1⟩
  -- in none of them
  have none_ : (∀ p, (s.queue p).contains t = false) → s1.Counted c := fun h => by
    have : ∀ p, s1.living p = s.living p := fun p => by have := row p; rw [h p] at this; simpa using this
    exact r.of ⟨this 0, by unfold urgent; simp only [this]⟩ cn rst
  unfold Ring.kills
  rw [hx]; dsimp only
  cases hk : x.kind with
  | sync => exact none_ fun p => by cases q : (s.queue p).contains t with | false => rfl | true => rw [only p q] at hk; cases hk
  | dedicated => exact none_ fun p => by cases q : (s.queue p).contains t with | false => rfl | true => rw [only p q] at hk; cases hk
  | queued p =>
    have oth : ∀ q, q ≠ p → s1.living q = s.living q := fun q n => by
      have := row q
      have z : (s.queue q).contains t = false := by cases h : (s.queue q).contains t with | false => rfl | true => have := (only q h).symm.trans hk; injection this with this; exact absurd this n
      rw [z] at this; simpa using this
    dsimp only
    rw [hd, Bool.false_or]
    cases h : (s.queue p).contains t with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact none_ fun q => by
        by_cases e : q = p
        · rw [e]; exact h
        · cases h' : (s.queue q).contains t with | false => rfl | true => have := (only q h').symm.trans hk; injection this with this; exact absurd this e
    | true =>
      have rp : s1.living p + 1 = s.living p := by have := row p; rw [h] at this; exact this
      obtain ⟨b1, b2⟩ := cn; obtain ⟨c1, c2, c3⟩ := rst
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases p0 : p = 0
      · subst p0
        simp only [↓reduceIte]
        have u : s1.urgent = s.urgent := by unfold urgent; rw [oth 8 (by omega), oth 7 (by omega), oth 6 (by omega), oth 5 (by omega), oth 4 (by omega), oth 3 (by omega), oth 2 (by omega), oth 1 (by omega)]
        exact ⟨by show c.queued - 1 = _; rw [r.queued]; omega, by show c.above = _; rw [r.above, u], by show c.idle = _; rw [c1, b1]; exact r.idle, by show _ → c.places = _; rw [c2, c3, b2]; exact r.places, by show c.isOver = _; rw [c3]; exact r.over⟩
      · simp only [p0, ↓reduceIte]
        have q0 : s1.living 0 = s.living 0 := oth 0 fun h => p0 h.symm
        by_cases p8 : p ≤ 8
        · simp only [p8, ↓reduceIte]
          have u : s1.urgent + 1 = s.urgent := by
            unfold urgent
            have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
            have o1 := oth 1; have o2 := oth 2; have o3 := oth 3; have o4 := oth 4; have o5 := oth 5; have o6 := oth 6; have o7 := oth 7; have o8 := oth 8
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at o1 o2 o3 o4 o5 o6 o7 o8 <;> omega
          exact ⟨by show c.queued = _; rw [r.queued, q0], by show c.above - 1 = _; rw [r.above]; omega, by show c.idle = _; rw [c1, b1]; exact r.idle, by show _ → c.places = _; rw [c2, c3, b2]; exact r.places, by show c.isOver = _; rw [c3]; exact r.over⟩
        · simp only [p8, ↓reduceIte]
          have u : s1.urgent = s.urgent := by
            unfold urgent; rw [oth 8 (by omega), oth 7 (by omega), oth 6 (by omega), oth 5 (by omega), oth 4 (by omega), oth 3 (by omega), oth 2 (by omega), oth 1 (by omega)]
          exact r.of ⟨q0, u⟩ ⟨b1, b2⟩ ⟨c1, c2, c3⟩

/-- One that's dead or has a value isn't counted. -/
theorem GoodAt.kills_none (g : s.GoodAt P [] loc) {t : Tid} {x : Task L V} (hx : s.tasks t = some x) (h : (x.val.isSome || x.dead) = true) : Ring.kills s c t = c := by
  unfold Ring.kills
  rw [hx]; dsimp only
  cases hk : x.kind with
  | queued p =>
    dsimp only
    cases hd : x.dead with
    | true => simp
    | false =>
      have : (s.queue p).contains t = false := by
        cases q : (s.queue p).contains t with
        | false => rfl
        | true =>
          obtain ⟨y, hy, hv, _⟩ := g.queued_there p (by simpa using q)
          rw [hx] at hy; cases hy
          rw [hv, hd] at h; cases h
      rw [this]; simp
  | _ => rfl

/-! ## The process ends -/

/-- **What `Queue::ends` does is what the step of `Line.lean` does.** -/
theorem ends_right (g : S.GoodAt P [] loc) (hl : S.line = []) (sh : S.shut = true) (r : ({ S with shut := b } : LSt M L V).Counted c) :
    (Ring.ends S c).s = S.starts ∧ (Ring.ends S c).s.Counted (Ring.ends S c).c ∧ (Ring.ends S c).c.idle = 0 := by
  have q1 : c.queued = S.living 0 := r.queued
  have q2 : c.above = S.urgent := r.above
  have q3 : c.idle = S.made - S.withTask := r.idle
  have rows : S.Rows := ⟨g.toQueue, fun p t ht => (g.has_thread (.inl ⟨p, ht⟩)).2, hl⟩
  obtain ⟨n, m, hM, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := Counts.claims_is (c := { c with isOver := true }) (how := .queues) (o := true) (N := 0) (W := S.withTask) (B := S.busy) (lent := S.lent) (made := S.made)
    (max := S.max) q1 q2 (by show c.idle = _; rw [q3]; simp [How.end_]) rfl (fun h => by cases h) (g.busy_lent hl) (by have := g.made; simpa [How.end_] using this) (fun h => by cases h) (fun _ => .inl rfl)
  have hm : m = S.made := by rw [hM]; rfl
  subst hm
  obtain ⟨p, hp⟩ : ∃ p : Claims, p = ({ c with isOver := true } : Counts).claims 0 .queues := ⟨_, rfl⟩
  have hp' : ({ c with isOver := true } : Counts).claims (0 : Nat) .queues = p := hp.symm
  rw [hp'] at a1 a6 a7 a8 a9 a10 a11 a12
  have wr : Ring.ends S c = ⟨(S.draws (p.looks .queues) S.queued p.all).made_ (S.draws (p.looks .queues) S.queued p.all).withTask, { p.c with idle := 0 }⟩ := by rw [hp]; rfl
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := draws_counts (p.looks .queues) S.queued n (Nat.le_refl _) rows (by omega)
  have sd := starts_draws S.made S.queued n (s := S) (more := p.looks .queues) (Nat.le_refl _) rows a2 (by omega) (fun h => by rw [sh] at h; cases h)
    (fun h => .inl (by rcases a5 (by omega) with q | ⟨q, _⟩; exact q; cases q)) (by rw [sh]; simpa using a6)
  rw [sh, ite_yes rfl] at sd
  have st : S.starts = (S.draws (p.looks .queues) S.queued n).made_ (S.withTask + n) := sd
  rw [wr, a1, d3, st]
  refine ⟨rfl, counted_made (by rw [d2]; exact a8) (by rw [d1]; exact a7) (by rw [d3]; simp) (fun hs => by rw [d6, sh] at hs; cases hs) (by rw [d6, sh]; exact a9), rfl⟩

/-- The process ends, and the thread goes on. -/
theorem counted_shut (r : s.Counted c) {h0 : LTh L} (hi : s.threads i = some h0) (hl : h0.lends = false) (g : s.GoodAt P [] loc) {f : LFr L} {fs : List (LFr L)} :
    ({ (({ s with shut := true } : LSt M L V).goes i (f :: fs)) with shut := s.shut } : LSt M L V).Counted c := by
  have il : i ≤ s.nextTask := Nat.le_of_not_lt fun h => by rw [g.threads i h] at hi; cases hi
  have o := Own.goes (s := s) (f := f) (fs := fs) hi hl
  exact r.after (s1 := s.goes i (f :: fs)) o (.same rfl) g il

end Tasks.LSt

#print axioms Tasks.LSt.Counted.after
#print axioms Tasks.LSt.Counted.drops
#print axioms Tasks.LSt.ends_right
