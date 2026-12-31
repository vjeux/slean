import TasksAsLeans.Draws

/-!
# What's handed in at once does what an entry of the line does

`hands_is`: `Ring.hands` makes of a state what `Line.lean`'s `works1` makes of it, and the counts are right after it if they were before.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s' S : LSt M L V} {loc : Tid → Option Place}

/-! ## Those that are handed in are queued -/

theorem count_same {t : Tid} (no : s.threads (t + 1) = none) (p : LTh L → Bool) (h : p { frames := [.starts t] } = false) : (s.ownThread t).count p = s.count p := by
  unfold count
  show ((List.range (s.nextTask + 1)).filter fun j => (upd s.threads (t + 1) _ j).any p).length = _
  congr 2; funext j
  simp only [upd]; split
  · next e => rw [e, no]; simp [h]
  · rfl

/-- One of them, and nobody is made for it: only its row grows, or it has a thread of its own. -/
theorem hand_one (late : Bool) {t : Tid} (no : s.threads (t + 1) = none) :
    (s.hand false t late).withTask = s.withTask ∧ (s.hand false t late).busy = s.busy ∧ (s.hand false t late).lent = s.lent ∧ (s.hand false t late).max = s.max ∧ (s.hand false t late).shut = s.shut ∧
      (s.hand false t late).tasks = s.tasks ∧ (s.hand false t late).made = s.made ∧ (∀ j, j ≠ t + 1 → (s.hand false t late).threads j = s.threads j) ∧
      (s.hand false t late).living 0 = s.living 0 + (Ring.isOne s (fun p dead => p = 0 && !dead) t).toNat ∧
      (s.hand false t late).urgent = s.urgent + (Ring.isOne s (fun p dead => p ≠ 0 && p ≤ 8 && !dead) t).toNat := by
  have same : s.withTask = s.withTask ∧ s.busy = s.busy ∧ s.lent = s.lent ∧ s.max = s.max ∧ s.shut = s.shut ∧ s.tasks = s.tasks ∧ s.made = s.made ∧ (∀ j, j ≠ t + 1 → s.threads j = s.threads j) ∧
      s.living 0 = s.living 0 + false.toNat ∧ s.urgent = s.urgent + false.toNat := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have pushed : ∀ (p : Nat) (x : Task L V), s.tasks t = some x → x.kind = .queued p → (x.dead = false ∨ late = true) →
      s.hand false t late = { s with queue := upd s.queue p (s.queue p ++ [t]) } := fun p x hx hk hd => by
    rw [hand_live hx hd hk]; rfl
  unfold hand at *
  unfold Ring.isOne
  cases hx : s.tasks t with
  | none => simp
  | some x =>
    simp only [Option.any_some]
    cases hk : x.kind with
    | dedicated =>
      simp only [Kind.isQueued, Bool.and_false, Bool.not_false, Bool.and_true]
      split
      · simp
      · split
        · refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, fun j n => by simp [ownThread, upd, n], rfl, rfl⟩
          · unfold withTask; rw [count_same no _ rfl]; rfl
          · unfold busy; rw [count_same no _ rfl]; rfl
          · unfold lent; rw [count_same no _ rfl]; rfl
        · simp
    | sync =>
      simp only [Kind.isQueued, Bool.and_false, Bool.not_false, Bool.and_true]
      split <;> simp
    | queued p =>
      by_cases hd : x.dead = false ∨ late = true
      · have e := pushed p x hx hk hd
        rw [hx] at e
        simp only [hk] at e
        rw [e]
        have lv : ∀ q, ({ s with queue := upd s.queue p (s.queue p ++ [t]) } : LSt M L V).living q = s.living q + (decide (q = p) && !x.dead).toNat := fun q => by
          unfold living
          show ((upd s.queue p (s.queue p ++ [t])) q).countP s.lives = _
          simp only [upd]
          by_cases e : q = p
          · subst e
            simp only [↓reduceIte, List.countP_append, List.countP_cons, List.countP_nil, decide_true, Bool.true_and]
            have : s.lives t = !x.dead := by unfold lives; rw [hx]; rfl
            rw [this]; cases x.dead <;> rfl
          · simp [e]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
        · rw [lv 0]; congr 2
          by_cases h : p = 0
          · subst h; simp
          · have : ¬ (0 : Nat) = p := fun e => h e.symm
            simp [h, this]
        · unfold urgent
          rw [lv 8, lv 7, lv 6, lv 5, lv 4, lv 3, lv 2, lv 1]
          cases hdd : x.dead with
          | true => simp
          | false =>
            simp only [Bool.not_false, Bool.and_true]
            by_cases h : p ≤ 8
            · have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
            · have : ∀ q, q ≤ 8 → ¬ q = p := fun q hq e => h (e ▸ hq)
              simp [h, this 8 (by omega), this 7 (by omega), this 6 (by omega), this 5 (by omega), this 4 (by omega), this 3 (by omega), this 2 (by omega), this 1 (by omega)]
      · -- a dead one that nobody hands in late
        have h1 : x.dead = true := by cases h : x.dead with | true => rfl | false => exact absurd (.inl h) hd
        have h2 : late = false := by cases h : late with | false => rfl | true => exact absurd (.inr h) hd
        simp only [h1, h2, Bool.false_and, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.and_false]
        simp

theorem among_cons {t : Tid} {ts : List Tid} (p : Nat → Bool → Bool) : Ring.among s (t :: ts) p = Ring.among s ts p + (Ring.isOne s p t).toNat := by
  unfold Ring.among; rw [List.countP_cons]; cases Ring.isOne s p t <;> rfl
theorem among_same {ts : List Tid} (h : s'.tasks = s.tasks) (p : Nat → Bool → Bool) : Ring.among s' ts p = Ring.among s ts p := by
  unfold Ring.among; congr 1; funext t; unfold Ring.isOne; rw [h]

/-- **All of them.** -/
theorem hands_same (late : Bool) : ∀ (ts : List Tid) {s : LSt M L V}, (∀ t ∈ ts, s.threads (t + 1) = none) → ts.Nodup →
    let F := ts.foldl (fun s t => s.hand false t late) s
    F.withTask = s.withTask ∧ F.busy = s.busy ∧ F.lent = s.lent ∧ F.max = s.max ∧ F.shut = s.shut ∧ F.tasks = s.tasks ∧ F.made = s.made ∧
      F.living 0 = s.living 0 + Ring.among s ts (fun p dead => p = 0 && !dead) ∧ F.urgent = s.urgent + Ring.among s ts (fun p dead => p ≠ 0 && p ≤ 8 && !dead)
  | [], s, _, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | t :: ts, s, no, nd => by
    obtain ⟨nt, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hand_one (s := s) late (no t (List.mem_cons_self ..))
    have ih := hands_same late ts (s := s.hand false t late) (fun u hu => by
      rw [a8 _ fun e => nt (Nat.succ.inj e ▸ hu)]; exact no u (List.mem_cons_of_mem _ hu)) nd
    have am := among_same (ts := ts) a6
    have ac := among_cons (s := s) (t := t) (ts := ts)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ih
    refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, ?_, ?_⟩
    · show (ts.foldl _ (s.hand false t late)).living 0 = _; rw [b8, am, ac, a9]; omega
    · show (ts.foldl _ (s.hand false t late)).urgent = _; rw [b9, am, ac, a10]; omega

/-- **With workers made for them:** as many as go into the queue, until there are enough. -/
theorem hands_made (new late : Bool) : ∀ (ts : List Tid) {s : LSt M L V} (m : Nat), (∀ t ∈ ts, s.threads (t + 1) = none) → ts.Nodup →
    ts.foldl (fun s t => s.hand new t late) (s.made_ m) =
      (ts.foldl (fun s t => s.hand false t late) s).made_ (if new && !s.shut then m + min (Ring.among s ts (fun _ dead => !dead || late)) (s.max + s.lent - m) else m)
  | [], s, m, _, _ => by simp [Ring.among]
  | t :: ts, s, m, no, nd => by
    obtain ⟨nt, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hand_one (s := s) late (no t (List.mem_cons_self ..))
    have g : (s.made_ m).hand new t late = (s.hand false t late).made_ (if new && !s.shut && Ring.isOne s (fun _ dead => !dead || late) t && decide (m < s.max + s.lent) then m + 1 else m) := by
      unfold hand Ring.isOne
      rw [show (s.made_ m).tasks = s.tasks from rfl]
      cases hx : s.tasks t with
      | none => simp
      | some x =>
        obtain ⟨k, v, c, d, cn, dd, pr⟩ := x
        cases k with
        | dedicated =>
          simp only [Option.any_some, Kind.isQueued, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
          cases dd <;> cases c.isSome <;> simp <;> rfl
        | sync =>
          simp only [Option.any_some, Kind.isQueued, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
          cases dd <;> simp
        | queued p =>
          simp only [Option.any_some, Kind.isQueued, Bool.and_true]
          cases dd <;> cases late <;> simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_and, Bool.or_true, Bool.or_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] <;>
          · unfold one
            rw [show (s.made_ m).lent = s.lent from rfl]
            show ({ (if (new && !s.shut && decide (m < s.max + s.lent)) = true then ({ s with made := m + 1 } : LSt M L V) else s.made_ m) with queue := _ } : LSt M L V) = _
            split <;> simp
    have ih := hands_made new late ts (s := s.hand false t late) (if new && !s.shut && Ring.isOne s (fun _ dead => !dead || late) t && decide (m < s.max + s.lent) then m + 1 else m) (fun u hu => by
      rw [a8 _ fun e => nt (Nat.succ.inj e ▸ hu)]; exact no u (List.mem_cons_of_mem _ hu)) nd
    simp only [List.foldl_cons]
    rw [g, ih, a5, a4, a3, among_same a6, among_cons]
    congr 1
    cases new <;> cases s.shut <;> cases Ring.isOne s (fun _ dead => !dead || late) t <;>
      simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, decide_eq_true_eq]
    split <;> omega

/-! ## The counts -/

/-- **The counts are right:** they're those of the state, with what stands in its line. -/
structure Counted (s : LSt M L V) (c : Counts) : Prop where
  queued : c.queued = s.living 0
  above : c.above = s.urgent
  idle : c.idle = s.made - s.withTask
  places : s.shut = false → c.places = s.max - s.busy
  over : c.isOver = s.shut

theorem counted_made {c : Counts} {m : Nat} (h1 : c.queued = s.living 0) (h2 : c.above = s.urgent) (h3 : c.idle = m - s.withTask) (h4 : s.shut = false → c.places = s.max - s.busy)
    (h5 : c.isOver = s.shut) : Counted (s.made_ m) c := ⟨h1, h2, h3, h4, h5⟩

/-- Where one count is made of two, thread by thread. -/
theorem count_two {f g d : Nat → Bool} (h : ∀ j, (f j).toNat = (g j).toNat + (d j).toNat) : ∀ l : List Nat, (l.filter f).length = (l.filter g).length + (l.filter d).length
  | [] => rfl
  | j :: l => by
    have ih := count_two h l
    have a := h j
    simp only [List.filter_cons]
    cases hf : f j <;> cases hg : g j <;> cases hd : d j <;> rw [hf, hg, hd] at a <;> simp at a <;> simp [ih] <;> omega

/-- Who has a task computes, or has given up its place. -/
theorem GoodAt.busy_lent {lim : List Tid} (g : s.GoodAt P lim loc) (e : s.line = []) : s.withTask = s.busy + s.lent := by
  have c := count_two (f := fun j => (s.threads j).any (·.worker)) (g := fun j => (s.threads j).any fun h => h.worker && !h.lends) (d := fun j => (s.threads j).any (·.lends)) (fun j => by
    cases hj : s.threads j with
    | none => rfl
    | some y =>
      cases hl : y.lends with
      | false => simp [hl]
      | true => simp [hl, g.lends_worker hj hl]) (List.range (s.nextTask + 1))
  have c : s.count (·.worker) = s.count (fun h => h.worker && !h.lends) + s.count (·.lends) := c
  unfold withTask busy lent
  rw [Empty.coming e, Empty.leaving e, Empty.returning e, c]; omega

/-- **Theorem.** What's handed in at once does what the entry would do, and the counts are right after it. -/
theorem hands_is (g : s.GoodAt P [] loc) {e : Entry} (h : s.line = [e]) (hw : e.waits = true → e.settle = false ∧ e.free = []) {c : Counts} (r : Counted s c)
    (h0 : s.shut = true → c.idle = 0) : (Ring.hands s c e).s = ({ s with line := [] } : LSt M L V).works1 e ∧ Counted (Ring.hands s c e).s (Ring.hands s c e).c := by
  obtain ⟨loc1, g1, ns⟩ := g.takes h
  have no : ∀ t ∈ e.free, s.threads (t + 1) = none := fun t ht => (g.has_thread (.inr ⟨e, by rw [h]; exact List.mem_cons_self .., ht⟩)).1
  have nd : e.free.Nodup := by have := g1.nodup .limbo; simpa [at_] using this
  -- without the entry
  obtain ⟨S, hS⟩ : ∃ S : LSt M L V, S = { s with line := [] } := ⟨_, rfl⟩
  have lS : S.line = [] := by rw [hS]
  have wS : s.withTask = S.withTask + e.settle.toNat := by
    rw [hS]; unfold withTask coming; rw [h]
    show s.count _ + s.back + _ = s.count _ + s.back + _ + _
    cases h1 : e.settle <;> simp [h1]
  have bS : s.busy = S.busy + e.settle.toNat + e.waits.toNat := by
    rw [hS]; unfold busy coming leaving; rw [h]
    show s.count _ + s.back + _ + _ = s.count _ + s.back + _ + _ + _ + _
    cases h1 : e.settle <;> cases h2 : e.waits <;> simp [h1, h2]
  rw [← hS] at g1 ⊢
  have wl := g1.busy_lent lS
  -- with those that are handed in
  obtain ⟨F, hF⟩ : ∃ F : LSt M L V, F = e.free.foldl (fun s t => s.hand false t e.late) S := ⟨_, rfl⟩
  have fs := hands_same e.late e.free (s := S) (fun t ht => by rw [hS]; exact no t ht) nd
  obtain ⟨loc2, g2, _⟩ := g1.hands false e.free fun t ht => by rw [hS]; exact ns t ht
  have ln := hands_line false e.free S (late := e.late)
  rw [← hF] at fs g2 ln
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fs
  have rows : F.Rows := ⟨g2.toQueue, fun p t ht => (g2.has_thread (.inl ⟨p, ht⟩)).2, ln.trans lS⟩
  -- what the thread does
  obtain ⟨how, hhow⟩ : ∃ how : How, how = if e.settle then .ends else if e.waits then .waits else .queues := ⟨_, rfl⟩
  have he : how.end_ = e.settle.toNat := by rw [hhow]; cases e.settle <;> cases e.waits <;> rfl
  have hwt : how.wait = e.waits.toNat := by
    rw [hhow]; cases h1 : e.waits with
    | false => cases e.settle <;> rfl
    | true => rw [(hw h1).1]; rfl
  have isW : how = .waits → e.waits = true := fun q => by
    cases h1 : e.waits with
    | true => rfl
    | false => rw [hhow, h1] at q; cases h2 : e.settle <;> rw [h2] at q <;> cases q
  obtain ⟨N, hN⟩ : ∃ N, N = Ring.among S e.free (fun _ dead => !dead || e.late) := ⟨_, rfl⟩
  have mS : S.made = s.made ∧ S.max = s.max ∧ S.shut = s.shut ∧ S.living 0 = s.living 0 ∧ S.urgent = s.urgent ∧ ∀ p, Ring.among s e.free p = Ring.among S e.free p := by rw [hS]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mS
  -- the entry makes as many workers
  have wk : S.works1 e = starts.go F.queued (F.made_ (madeBy how s.shut N s.made S.withTask (s.max + S.lent))) := by
    have q : ∀ m, (F.made_ m).queued = F.queued := fun _ => rfl
    have go : ∀ {A : LSt M L V} {m : Nat}, A = F.made_ m → starts.go A.queued A = starts.go F.queued (F.made_ m) := fun e => by rw [e, q]
    rw [works1_any]
    refine go ?_
    cases h1 : e.waits with
    | true =>
      obtain ⟨h2, h3⟩ := hw h1
      have hq : how = .waits := by rw [hhow, h1, h2]; rfl
      have eF : F = S := by rw [hF, h3]; rfl
      rw [h3, List.foldl_nil, eF, hq]
      unfold spare one none_ madeBy
      rw [h1, h2, ← m1, ← m3]
      simp only [↓reduceIte, Bool.toNat_false, Nat.add_zero, Nat.lt_succ_self, decide_true, Bool.and_true]
      cases hs : S.shut with
      | true => simp
      | false =>
        by_cases h : S.made ≤ S.withTask
        · simp [h, hs]
        · simp [h]
    | false =>
      have e1 : S.spare (S.none_ e.settle) e = S.made_ S.made := by unfold spare; rw [h1]; rfl
      rw [e1, hands_made (S.none_ e.settle) e.late e.free (s := S) S.made (fun t ht => by rw [hS]; exact no t ht) nd, ← hF, ← hN]
      congr 1
      have nn : S.none_ e.settle = decide (S.made ≤ S.withTask + how.end_) := by unfold none_; rw [he]
      rw [nn, ← m1, ← m2, ← m3]
      unfold madeBy
      cases S.shut with
      | true => simp
      | false =>
        have nw : how ≠ .waits := fun q => by rw [isW q] at h1; cases h1
        cases how with
        | waits => exact absurd rfl nw
        | queues => simp
        | ends => simp
  -- and as many are claimed
  have hq' : ({ c with queued := c.queued + (Ring.among s e.free (fun p dead => p = 0 && !dead) : Nat), above := c.above + (Ring.among s e.free (fun p dead => p ≠ 0 && p ≤ 8 && !dead) : Nat) } : Counts).queued = (F.living 0 : Nat) := by
    show c.queued + _ = _
    rw [r.queued, f8, m6, m4]; simp
  have ha' : ({ c with queued := c.queued + (Ring.among s e.free (fun p dead => p = 0 && !dead) : Nat), above := c.above + (Ring.among s e.free (fun p dead => p ≠ 0 && p ≤ 8 && !dead) : Nat) } : Counts).above = (F.urgent : Nat) := by
    show c.above + _ = _
    rw [r.above, f9, m6, m5]; simp
  obtain ⟨n, m, hM, q1, q2, q3, q4, q5, q6, q7, q8, qo, q9, q10, q11⟩ := Counts.claims_is (how := how) (o := s.shut) (N := N) (W := S.withTask) (B := S.busy) (lent := S.lent) (made := s.made) (max := s.max) hq' ha'
    (by show c.idle = _; rw [r.idle, wS, he]; push_cast; omega) (by show c.isOver = _; exact r.over)
    (fun h => by show c.places = _; rw [r.places h, bS, he, hwt]; push_cast; omega) wl (by have := g.made; rw [wS] at this; rw [he]; exact this)
    (fun h => by rw [hN, (hw (isW h)).2]; rfl) (fun h => .inr (h0 h))
  obtain ⟨p, hp'⟩ : ∃ p : Claims, p = ({ c with queued := c.queued + (Ring.among s e.free (fun p dead => p = 0 && !dead) : Nat), above := c.above + (Ring.among s e.free (fun p dead => p ≠ 0 && p ≤ 8 && !dead) : Nat) } : Counts).claims N how := ⟨_, rfl⟩
  rw [← hp'] at q1 q6 q7 q8 qo q9 q10 q11
  -- the ring's state, written out
  have wr : Ring.hands s c e = ⟨(F.draws (p.looks how) F.queued p.all).made_ (p.c.idle.toNat + (F.draws (p.looks how) F.queued p.all).withTask), p.c⟩ := by
    rw [hp', hN, hhow, hF, hS]; rfl
  rw [wr, wk, ← hM, q1]
  have dc := draws_counts (p.looks how) F.queued n (Nat.le_refl _) rows (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dc
  have sd := starts_draws m F.queued n (s := F) (more := p.looks how) (Nat.le_refl _) rows (by rw [f1]; exact q2) q3 (by rw [f5, f2, f4, m2, m3]; exact q4)
    (by rw [f1, f5, f2, f4, m2, m3]; exact q5) (by rw [f1, f5, f2, f4, m2, m3]; exact q6)
  rw [sd, f5, m3, f1]
  -- how many are idle then
  have il : p.c.idle.toNat + (S.withTask + n) = if s.shut then S.withTask + n else m := by
    cases hs : s.shut with
    | true =>
      have : p.c.idle = 0 := by
        by_cases hh : how = .queues
        · rw [q11 hs hh]
          have mm : m = s.made := by rw [hM, hs]; rfl
          have := h0 hs; rw [r.idle, wS] at this
          have he0 : e.settle.toNat = 0 := by rw [← he, hh]; rfl
          push_cast at this
          omega
        · exact q10 hs hh
      rw [this]; simp
    | false => rw [(q9 hs).1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  rw [d3, f1, il]
  refine ⟨rfl, counted_made (by rw [d2]; exact q8) (by rw [d1]; exact q7) ?_ (fun hs => ?_) (by rw [d6, f5, m3]; exact qo)⟩
  · rw [d3, f1, ← il]
    have : 0 ≤ p.c.idle := by
      cases hs : s.shut with
      | true =>
        by_cases hh : how = .queues
        · rw [q11 hs hh]; omega
        · rw [q10 hs hh]; exact Int.le_refl _
      | false => rw [(q9 hs).1]; omega
    push_cast; omega
  · rw [d6, f5, m3] at hs
    rw [(q9 hs).2, d5, d4, f4, f2, m2, Int.natCast_add, Int.sub_sub]

end Tasks.LSt

#print axioms Tasks.LSt.hands_same
#print axioms Tasks.LSt.hands_made
#print axioms Tasks.LSt.hands_is
