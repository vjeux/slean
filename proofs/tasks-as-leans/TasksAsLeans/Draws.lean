import TasksAsLeans.Claims
import TasksAsLeans.Fair

/-!
# What idle workers take, and the first ones that live

`starts_draws`: what `Line.lean`'s `starts` lets begin, one after the other, are the first so many living ones, where so many is what `Queue::claims` claims.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s' S : LSt M L V} {loc : Tid → Option Place}

/-! ## How many living ones are queued -/

def lives (s : LSt M L V) (t : Tid) : Bool := !(s.tasks t).any (·.dead)
/-- With that priority. -/
def living (s : LSt M L V) (p : Nat) : Nat := (s.queue p).countP s.lives
/-- The urgent ones. -/
def urgent (s : LSt M L V) : Nat := s.living 8 + s.living 7 + s.living 6 + s.living 5 + s.living 4 + s.living 3 + s.living 2 + s.living 1

theorem living_same (h : ∀ p, s'.queue p = s.queue p) (l : ∀ p, ∀ t ∈ s.queue p, s'.lives t = s.lives t) : s'.living 0 = s.living 0 ∧ s'.urgent = s.urgent := by
  have : ∀ p, s'.living p = s.living p := fun p => by
    unfold living; rw [h p]
    exact List.countP_congr fun t ht => by rw [l p t ht]
  unfold urgent
  simp only [this, and_self]

/-- The first one, and those of a higher priority: there are none. -/
theorem first_above {t : Tid} (h : s.first = some (t, s')) : ∃ p ts, p ≤ 8 ∧ s.queue p = t :: ts ∧ s' = { s with queue := upd s.queue p ts } ∧ ∀ q, p < q → q ≤ 8 → s.queue q = [] := by
  have all : ∀ (ps : List Nat), ps.Pairwise (fun a b => b < a) → (ps.findSome? fun p => match s.queue p with
      | [] => none
      | t :: ts => some (t, ({ s with queue := upd s.queue p ts } : LSt M L V))) = some (t, s') →
      ∃ p ts, p ∈ ps ∧ s.queue p = t :: ts ∧ s' = { s with queue := upd s.queue p ts } ∧ ∀ q ∈ ps, p < q → s.queue q = [] := fun ps => by
    induction ps with
    | nil => intro _ h; cases h
    | cons p ps ih =>
      intro w h
      rw [List.findSome?_cons] at h
      have ⟨w1, w2⟩ := List.pairwise_cons.mp w
      cases e : s.queue p with
      | nil =>
        rw [e] at h
        obtain ⟨p', ts, m, e', r, ab⟩ := ih w2 h
        exact ⟨p', ts, List.mem_cons_of_mem _ m, e', r, fun q hq lt => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact e
          · exact ab q hq lt⟩
      | cons u us =>
        rw [e] at h; cases h
        exact ⟨p, us, List.mem_cons_self .., e, rfl, fun q hq lt => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact absurd lt (Nat.lt_irrefl _)
          · exact absurd (w1 q hq) (by omega)⟩
  obtain ⟨p, ts, m, e, r, ab⟩ := all [8, 7, 6, 5, 4, 3, 2, 1, 0] (by simp) h
  refine ⟨p, ts, ?_, e, r, fun q lt l => ab q ?_ lt⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem none_living (h : s.first = none) : s.living 0 = 0 ∧ s.urgent = 0 := by
  have e := first_empty.mp h
  have z : ∀ p ∈ [8, 7, 6, 5, 4, 3, 2, 1, 0], s.living p = 0 := fun p hp => by unfold living; rw [e p hp]; rfl
  unfold urgent
  rw [z 0 (by simp), z 1 (by simp), z 2 (by simp), z 3 (by simp), z 4 (by simp), z 5 (by simp), z 6 (by simp), z 7 (by simp), z 8 (by simp)]
  exact ⟨rfl, rfl⟩

/-- Without a dead one there are as many living ones. -/
theorem first_dead {t : Tid} (h : s.first = some (t, s')) (d : s.lives t = false) : s'.living 0 = s.living 0 ∧ s'.urgent = s.urgent := by
  obtain ⟨p, ts, _, e, rfl, _⟩ := first_above h
  have : ∀ q, ({ s with queue := upd s.queue p ts } : LSt M L V).living q = s.living q := fun q => by
    unfold living
    show ((upd s.queue p ts) q).countP s.lives = _
    simp only [upd]; split
    · next e' => subst e'; rw [e, List.countP_cons, d]; simp
    · rfl
  unfold urgent; simp only [this, and_self]

/-- A living one that's first is an urgent one if there's any. -/
theorem first_living {t : Tid} (h : s.first = some (t, s')) (d : s.lives t = true) :
    (0 < s.urgent ∧ s'.urgent + 1 = s.urgent ∧ s'.living 0 = s.living 0) ∨ (s.urgent = 0 ∧ s'.urgent = 0 ∧ s'.living 0 + 1 = s.living 0) := by
  obtain ⟨p, ts, p8, e, rfl, ab⟩ := first_above h
  have own : ({ s with queue := upd s.queue p ts } : LSt M L V).living p + 1 = s.living p := by
    unfold living
    show ((upd s.queue p ts) p).countP s.lives + 1 = _
    simp only [upd, ↓reduceIte]; rw [e, List.countP_cons, d]; simp
  have other : ∀ q, q ≠ p → ({ s with queue := upd s.queue p ts } : LSt M L V).living q = s.living q := fun q n => by
    unfold living
    show ((upd s.queue p ts) q).countP s.lives = _
    simp only [upd, n, ↓reduceIte]
  have none_ : ∀ q, p < q → q ≤ 8 → s.living q = 0 := fun q a b => by unfold living; rw [ab q a b]; rfl
  unfold urgent
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right
    rw [other 1 (by omega), other 2 (by omega), other 3 (by omega), other 4 (by omega), other 5 (by omega), other 6 (by omega), other 7 (by omega), other 8 (by omega)]
    rw [none_ 1 (by omega) (by omega), none_ 2 (by omega) (by omega), none_ 3 (by omega) (by omega), none_ 4 (by omega) (by omega), none_ 5 (by omega) (by omega), none_ 6 (by omega) (by omega),
      none_ 7 (by omega) (by omega), none_ 8 (by omega) (by omega)]
    exact ⟨rfl, rfl, own⟩
  · left; have := other 0 (by omega); have := other 2 (by omega); have := other 3 (by omega); have := other 4 (by omega); have := other 5 (by omega); have := other 6 (by omega); have := other 7 (by omega); have := other 8 (by omega); omega
  · left; have := other 0 (by omega); have := other 1 (by omega); have := other 3 (by omega); have := other 4 (by omega); have := other 5 (by omega); have := other 6 (by omega); have := other 7 (by omega); have := other 8 (by omega); omega
  · left; have := other 0 (by omega); have := other 1 (by omega); have := other 2 (by omega); have := other 4 (by omega); have := other 5 (by omega); have := other 6 (by omega); have := other 7 (by omega); have := other 8 (by omega); omega
  · left; have := other 0 (by omega); have := other 1 (by omega); have := other 2 (by omega); have := other 3 (by omega); have := other 5 (by omega); have := other 6 (by omega); have := other 7 (by omega); have := other 8 (by omega); omega
  · left; have := other 0 (by omega); have := other 1 (by omega); have := other 2 (by omega); have := other 3 (by omega); have := other 4 (by omega); have := other 6 (by omega); have := other 7 (by omega); have := other 8 (by omega); omega
  · left; have := other 0 (by omega); have := other 1 (by omega); have := other 2 (by omega); have := other 3 (by omega); have := other 4 (by omega); have := other 5 (by omega); have := other 7 (by omega); have := other 8 (by omega); omega
  · left; have := other 0 (by omega); have := other 1 (by omega); have := other 2 (by omega); have := other 3 (by omega); have := other 4 (by omega); have := other 5 (by omega); have := other 6 (by omega); have := other 8 (by omega); omega
  · left; have := other 0 (by omega); have := other 1 (by omega); have := other 2 (by omega); have := other 3 (by omega); have := other 4 (by omega); have := other 5 (by omega); have := other 6 (by omega); have := other 7 (by omega); omega

/-! ## One that begins -/

/-- A new thread counts as one. -/
theorem count_new {t : Tid} (no : s.threads (t + 1) = none) (lt : t < s.nextTask) (l : L) (w b : Bool) (p : LTh L → Bool) :
    (s.add t l w b).count p = s.count p + (p { frames := [.runs (some t) l], worker := w, ready := b }).toNat := by
  have := count_set (fun j => (s.threads j).any p) (t + 1) (p { frames := [.runs (some t) l], worker := w, ready := b }) (s.nextTask + 1) (Nat.succ_lt_succ lt)
  rw [no, Option.any_none, Bool.toNat_false, Nat.add_zero] at this
  rw [← show ((List.range (s.nextTask + 1)).filter fun j => (s.threads j).any p).length = s.count p from rfl, ← this]
  unfold count
  show ((List.range (s.nextTask + 1)).filter fun j => (upd s.threads (t + 1) _ j).any p).length = _
  congr 2; funext j
  simp only [upd]; split <;> rfl

/-- What `starts` and `draws` need of a state. -/
structure Rows (s : LSt M L V) : Prop where
  queue : s.Queue
  less : ∀ p, ∀ t ∈ s.queue p, t < s.nextTask
  line : s.line = []

theorem Rows.first (g : s.Rows) {t : Tid} (h : s.first = some (t, s')) : s'.Rows ∧ (∀ p, t ∉ s'.queue p) ∧ t < s'.nextTask ∧ s'.threads (t + 1) = none ∧ ∃ x, s'.tasks t = some x ∧ (x.dead = false → x.code.isSome) := by
  obtain ⟨q, n, x, hx, hc⟩ := g.queue.first h
  obtain ⟨h1, _, _, h4, h5, _⟩ := first_rest h
  obtain ⟨p, ts, _, e, rfl⟩ := first_is h
  refine ⟨⟨q, fun p' u hu => ?_, h4.trans g.line⟩, n, ?_, ?_, x, hx, hc⟩
  · have m : u ∈ upd s.queue p ts p' := hu
    simp only [upd] at m
    split at m
    · next e' => subst e'; exact g.less p' u (by rw [e]; exact List.mem_cons_of_mem _ m)
    · exact g.less p' u m
  · exact g.less p t (by rw [e]; exact List.mem_cons_self ..)
  · exact g.queue.2 p t (by rw [e]; exact List.mem_cons_self ..)

/-- It begins: one more has a task, and computes; and none of the living ones that are queued is gone by that. -/
theorem Rows.begins (g : s.Rows) {t : Tid} (n : ∀ p, t ∉ s.queue p) (lt : t < s.nextTask) (no : s.threads (t + 1) = none) {l : L} (h : s.begins t = some (s', l)) :
    (s'.add t l true false).Rows ∧ (s'.add t l true false).withTask = s.withTask + 1 ∧ (s'.add t l true false).busy = s.busy + 1 ∧ (s'.add t l true false).max = s.max ∧
      (s'.add t l true false).shut = s.shut ∧ (s'.add t l true false).made = s.made ∧ (s'.add t l true false).queued = s.queued ∧
      (s'.add t l true false).living 0 = s.living 0 ∧ (s'.add t l true false).urgent = s.urgent := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := begins_threads h
  have sm : s'.max = s.max ∧ s'.shut = s.shut := by
    simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, _, ⟨f, c⟩, _, h⟩ := h; cases h; exact ⟨rfl, rfl⟩
  have no' : s'.threads (t + 1) = none := by rw [b1]; exact no
  have lt' : t < s'.nextTask := by rw [b6]; exact lt
  have w1 := count_new no' lt' l true false (·.worker)
  have w2 := count_new no' lt' l true false (fun h => h.worker && !h.lends)
  have c0 : ∀ p, s'.count p = s.count p := fun p => by unfold count; rw [b1, b6]
  rw [c0] at w1 w2
  have ln : s'.line = [] := b5.trans g.line
  have k := begins_keeps h
  have lv : ∀ u, (s'.add t l true false).lives u = s.lives u := fun u => by
    have q := congrArg (Option.map (·.dead)) (k u)
    show (!(s'.tasks u).any (·.dead)) = (!(s.tasks u).any (·.dead))
    cases h1 : s'.tasks u <;> cases h2 : s.tasks u <;> simp_all [bare]
  refine ⟨⟨(g.queue.begins n h).add (fun p => by rw [b2]; exact n p) l true false, fun p u hu => ?_, ln⟩, ?_, ?_, sm.1, sm.2, b3, ?_, living_same (fun p => congrFun b2 p) fun _ u _ => lv u⟩
  · show u < s'.nextTask
    rw [b6]; exact g.less p u (by have hu : u ∈ s'.queue p := hu; rw [b2] at hu; exact hu)
  · unfold withTask coming
    show (s'.add t l true false).count (·.worker) + s'.back + (s'.line.filter _).length = _
    rw [w1, b4, ln, g.line]; simp; omega
  · unfold busy coming leaving
    show (s'.add t l true false).count (fun h => h.worker && !h.lends) + s'.back + (s'.line.filter _).length + (s'.line.filter _).length = _
    rw [w2, b4, ln, g.line]; simp; omega
  · show s'.queued = _; unfold queued; rw [b2]

/-! ## So many of them -/

/-- **What that does to the counts.** -/
theorem draws_counts (more : Bool) : ∀ (f n : Nat) {s : LSt M L V}, s.queued ≤ f → s.Rows → n ≤ s.living 0 + s.urgent →
    (s.draws more f n).urgent = s.urgent - min n s.urgent ∧ (s.draws more f n).living 0 = s.living 0 - (n - min n s.urgent) ∧ (s.draws more f n).withTask = s.withTask + n ∧
      (s.draws more f n).busy = s.busy + n ∧ (s.draws more f n).max = s.max ∧ (s.draws more f n).shut = s.shut ∧ (s.draws more f n).line = []
  | 0, n, s, q, g, hn => by
    have h : s.first = none := by
      cases h : s.first with
      | none => rfl
      | some b => have := (first_rest (s' := b.2) (t := b.1) h).2.2.2.2.2; omega
    obtain ⟨z1, z2⟩ := none_living h
    have n0 : n = 0 := by omega
    subst n0
    exact ⟨by simp [draws], by simp [draws], rfl, rfl, rfl, rfl, g.line⟩
  | f + 1, n, s, q, g, hn => by
    have same : ∀ {s : LSt M L V}, s.line = [] → s.urgent = s.urgent - min 0 s.urgent ∧ s.living 0 = s.living 0 - (0 - min 0 s.urgent) ∧ s.withTask = s.withTask + 0 ∧ s.busy = s.busy + 0 ∧ s.max = s.max ∧ s.shut = s.shut ∧ s.line = [] :=
      fun h => ⟨by simp, by simp, rfl, rfl, rfl, rfl, h⟩
    unfold draws
    split
    · next c => obtain rfl : n = 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact c.1
                exact same g.line
    · cases hf : s.first with
      | none =>
        obtain ⟨z1, z2⟩ := none_living hf
        obtain rfl : n = 0 := by omega
        exact same g.line
      | some b =>
        obtain ⟨t, s1⟩ := b
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := first_rest hf
        have cn : s1.withTask = s.withTask ∧ s1.busy = s.busy ∧ s1.max = s.max ∧ s1.shut = s.shut ∧ s1.tasks = s.tasks := by
          obtain ⟨p, ts, _, _, rfl⟩ := first_is hf; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨g1, nq, lt, no, x, hx, hc⟩ := g.first hf
        dsimp only
        split
        · next hd =>
          have dl : s.lives t = false := by unfold lives; rw [← cn.2.2.2.2, hd]; rfl
          obtain ⟨l1, l2⟩ := first_dead hf dl
          have ih := draws_counts more f n (s := s1) (by omega) g1 (by omega)
          rw [l1, l2, cn.1, cn.2.1, cn.2.2.1, cn.2.2.2.1] at ih
          exact ih
        · next hd =>
          have dl : s.lives t = true := by unfold lives; rw [← cn.2.2.2.2]; simpa using hd
          split
          · next c => subst c; exact same g.line
          · next c =>
            have hd' : x.dead = false := by simpa [hx] using hd
            obtain ⟨⟨fr, cd⟩, hcd⟩ := Option.isSome_iff_exists.mp (hc hd')
            have hb : s1.begins t = some (s1.setTask t { x with code := none }, cd (fr.bind fun f => (s1.tasks f).bind (·.val))) := by simp [LSt.begins, hx, hcd]
            rw [hb]
            obtain ⟨g2, w1, w2, w3, w4, w5, w6, w7, w8⟩ := g1.begins nq lt no hb
            have li := first_living hf dl
            have ih := draws_counts more f (n - 1) (by omega : (s1.setTask t { x with code := none } |>.add t _ true false).queued ≤ f) g2 (by omega)
            rw [w1, w2, w3, w4, w7, w8, cn.1, cn.2.1, cn.2.2.1, cn.2.2.2.1] at ih
            dsimp only
            obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
            exact ⟨by omega, by omega, by omega, by omega, i5, i6, i7⟩

/-! ## What `starts` takes is that -/

/-- `s`, but `m` workers have been made. -/
abbrev made_ (s : LSt M L V) (m : Nat) : LSt M L V := { s with made := m }

theorem first_made (m : Nat) : (s.made_ m).first = s.first.map fun (t, s) => (t, s.made_ m) := by
  unfold first
  generalize [8, 7, 6, 5, 4, 3, 2, 1, 0] = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.findSome?_cons]
    rw [show (s.made_ m).queue = s.queue from rfl]
    cases s.queue p with
    | nil => exact ih
    | cons t ts => rfl
theorem begins_made (m : Nat) (t : Tid) : (s.made_ m).begins t = (s.begins t).map fun (s, l) => (s.made_ m, l) := by
  unfold begins
  rw [show (s.made_ m).tasks = s.tasks from rfl]
  cases hx : s.tasks t with
  | none => rfl
  | some x => cases h : x.code with
    | none => simp [h]
    | some c => simp only [Option.bind_eq_bind, Option.bind_some, h]; rfl

theorem allLeave_made {m : Nat} (h : s.withTask ≤ m) : (s.made_ m).allLeave = s.made_ (if s.shut then s.withTask else m) := by
  unfold allLeave
  rw [show (s.made_ m).shut = s.shut from rfl]
  split
  · show ({ s with made := min m s.withTask } : LSt M L V) = _
    rw [Nat.min_eq_right h]
  · rfl

/-- **`starts` lets the first `n` living ones begin,** if nobody is idle after these, or no more may run, or no more are queued. -/
theorem starts_draws (m : Nat) : ∀ (f n : Nat) {s : LSt M L V} {more : Bool}, s.queued ≤ f → s.Rows → s.withTask + n ≤ m → n ≤ s.living 0 + s.urgent →
    (s.shut = false → n = 0 ∨ s.busy + n ≤ s.max) → (n < s.living 0 + s.urgent → n = m - s.withTask ∨ (s.shut = false ∧ s.max ≤ s.busy + n)) →
    more = (decide (s.withTask + n < m) && (s.shut || decide (s.busy + n < s.max))) →
    starts.go f (s.made_ m) = (s.draws more f n).made_ (if s.shut then s.withTask + n else m)
  | 0, n, s, more, q, g, wm, nl, nr, st, hm => by
    have h : s.first = none := by
      cases h : s.first with
      | none => rfl
      | some b => have := (first_rest (s' := b.2) (t := b.1) h).2.2.2.2.2; omega
    obtain ⟨z1, z2⟩ := none_living h
    obtain rfl : n = 0 := by omega
    exact allLeave_made wm
  | f + 1, n, s, more, q, g, wm, nl, nr, st, hm => by
    have il : (s.made_ m).idle = m - s.withTask := rfl
    have rm : (s.made_ m).room = (s.shut || decide (s.busy < s.max)) := by
      unfold room
      show (s.shut || decide (s.busy < s.max + s.returning)) = _
      rw [Empty.returning g.line, Nat.add_zero]
    unfold starts.go draws
    rw [il, rm]
    by_cases c : m - s.withTask = 0 ∨ (s.shut = false ∧ s.max ≤ s.busy)
    · -- nobody is idle, or no more may run
      have n0 : n = 0 := by
        rcases c with c | ⟨c1, c2⟩
        · omega
        · rcases nr c1 with r | r <;> omega
      subst n0
      have mf : more = false := by
        rw [hm]
        rcases c with c | ⟨c1, c2⟩
        · have : ¬ s.withTask < m := by omega
          simp [this]
        · have : ¬ s.busy < s.max := by omega
          simp [this, c1]
      have e1 : (decide (m - s.withTask = 0) || !(s.shut || decide (s.busy < s.max))) = true := by
        rcases c with c | ⟨c1, c2⟩
        · simp [c]
        · have : ¬ s.busy < s.max := by omega
          simp [this, c1]
      rw [mf]
      simp only [e1, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, Nat.add_zero]
      congr 1
      split
      · next c3 =>
        rcases c with c | ⟨c1, _⟩
        · omega
        · rw [c3] at c1; cases c1
      · rfl
    · have c1 : m - s.withTask ≠ 0 := fun h => c (.inl h)
      have c2 : s.shut = true ∨ s.busy < s.max := by
        cases h : s.shut with
        | true => exact .inl rfl
        | false => exact .inr (Nat.lt_of_not_le fun l => c (.inr ⟨h, l⟩))
      have e1 : (decide (m - s.withTask = 0) || !(s.shut || decide (s.busy < s.max))) = false := by
        rcases c2 with h | h <;> simp [c1, h]
      have e2 : (decide (n = 0) && !more) = false := by
        by_cases h : n = 0
        · have : more = true := by
            rw [hm, h]
            have : s.withTask < m := by omega
            rcases c2 with h | h <;> simp [this, h]
          simp [this]
        · simp [h]
      rw [first_made]
      simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
      cases hf : s.first with
      | none =>
        obtain ⟨z1, z2⟩ := none_living hf
        obtain rfl : n = 0 := by omega
        exact allLeave_made (by omega)
      | some b =>
        obtain ⟨t, s1⟩ := b
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := first_rest hf
        have cn : s1.withTask = s.withTask ∧ s1.busy = s.busy ∧ s1.max = s.max ∧ s1.shut = s.shut ∧ s1.tasks = s.tasks := by
          obtain ⟨p, ts, _, _, rfl⟩ := first_is hf; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨g1, nq, lt, no, x, hx, hc⟩ := g.first hf
        simp only [Option.map_some]
        rw [show (s1.made_ m).tasks = s1.tasks from rfl]
        split
        · next hd =>
          have dl : s.lives t = false := by unfold lives; rw [← cn.2.2.2.2, hd]; rfl
          obtain ⟨l1, l2⟩ := first_dead hf dl
          have ih := starts_draws m f n (s := s1) (more := more) (by omega) g1 (by omega) (by omega) (by rw [cn.2.2.2.1, cn.2.1, cn.2.2.1]; exact nr) (by rw [l1, l2, cn.1, cn.2.2.2.1, cn.2.1, cn.2.2.1]; exact st)
            (by rw [cn.1, cn.2.2.2.1, cn.2.1, cn.2.2.1]; exact hm)
          rw [cn.1, cn.2.2.2.1] at ih
          exact ih
        · next hd =>
          have dl : s.lives t = true := by unfold lives; rw [← cn.2.2.2.2]; simpa using hd
          have li := first_living hf dl
          have n1 : n ≠ 0 := fun h => by
            subst h
            rcases st (by omega) with h | ⟨h1, h2⟩
            · exact c1 h.symm
            · rcases c2 with c2 | c2
              · rw [h1] at c2; cases c2
              · omega
          have hd' : x.dead = false := by simpa [hx] using hd
          obtain ⟨⟨fr, cd⟩, hcd⟩ := Option.isSome_iff_exists.mp (hc hd')
          have hb : s1.begins t = some (s1.setTask t { x with code := none }, cd (fr.bind fun f => (s1.tasks f).bind (·.val))) := by simp [LSt.begins, hx, hcd]
          rw [begins_made, hb]
          obtain ⟨g2, w1, w2, w3, w4, w5, w6, w7, w8⟩ := g1.begins nq lt no hb
          simp only [n1, ↓reduceIte, Option.map_some]
          have ih := starts_draws m f (n - 1) (more := more) (by omega : (s1.setTask t { x with code := none } |>.add t (cd (fr.bind fun f => (s1.tasks f).bind (·.val))) true false).queued ≤ f) g2 (by omega) (by omega)
            (by rw [w4, w2, w3, cn.2.2.2.1, cn.2.1, cn.2.2.1]; intro h; right; rcases nr h with r | r <;> omega)
            (by rw [w7, w8, w1, w4, w2, w3, cn.1, cn.2.2.2.1, cn.2.1, cn.2.2.1]; intro h; rcases st (by omega) with r | ⟨r1, r2⟩
                · left; omega
                · right; exact ⟨r1, by omega⟩)
            (by rw [w1, w4, w2, w3, cn.1, cn.2.2.2.1, cn.2.1, cn.2.2.1, hm]
                have e3 : s.withTask + 1 + (n - 1) = s.withTask + n := by omega
                have e4 : s.busy + 1 + (n - 1) = s.busy + n := by omega
                rw [e3, e4])
          rw [w1, w4, cn.1, cn.2.2.2.1] at ih
          have e5 : s.withTask + 1 + (n - 1) = s.withTask + n := by omega
          rw [e5] at ih
          exact ih

end Tasks.LSt

#print axioms Tasks.LSt.draws_counts
#print axioms Tasks.LSt.starts_draws
