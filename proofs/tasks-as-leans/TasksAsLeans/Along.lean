import TasksAsLeans.Marks

/-!
# Along a piece of official Lean's run

What stays along steps that aren't the thread `i`'s, and who has to move for the lock, a new worker and one that comes back to be gone at the end.
-/

namespace Tasks

section general
variable {S W : Type} {moves : S → W → Option S}

/-- Somewhere in the piece `k` it's `w` that could move. -/
def Chain.Can (c : Chain moves) (w : W) (k : Nat) : Prop :=
  ∃ l1 a l2, c.l k = l1 ++ l2 ∧ (moves a w).isSome = true ∧ Path moves (c.st k) l1 a ∧ Path moves a l2 (c.st (k + 1))

/-- **Fair, piece by piece:** whoever could move in piece after piece does so in piece after piece. -/
theorem Chain.fair (c : Chain moves) (h : ∀ w, (∀ n, ∃ k, n ≤ k ∧ c.Can w k) → ∀ n, ∃ k, n ≤ k ∧ ∃ a, (a, w) ∈ c.l k) : c.run.Fair := by
  intro w can n
  have can' : ∀ n, ∃ k, n ≤ k ∧ c.Can w k := fun n => by
    obtain ⟨m, hm, q⟩ := can (c.pos n)
    obtain ⟨k, _, h1, h2, cs⟩ := c.at_cases m
    have : n ≤ k := Nat.le_of_not_lt fun l => by
      have : c.pos (k + 1) ≤ c.pos n := c.pos_mono l
      omega
    refine ⟨k, this, ?_⟩
    rcases cs with ⟨e, st, _⟩ | ⟨l1, a, w', l2, e, st, _, p2, p1⟩
    · refine ⟨[], c.st k, [], by rw [e]; rfl, by rw [← st]; exact q, .nil, ?_⟩
      have := c.path k; rw [e] at this; exact this
    · exact ⟨l1, a, (a, w') :: l2, e, by rw [← st]; exact q, p1, p2⟩
  obtain ⟨k, hk, a, ha⟩ := h w can' n
  obtain ⟨m, hm, q, _⟩ := c.who_mem ha
  exact ⟨m, Nat.le_trans hk (Nat.le_trans (c.le_pos k) hm), q⟩

end general

variable {M L V : Type} {P : Prog M L V} {a b : State M L V} {l : List (State M L V × Official.Who)} {i : Thr}

/-- What stays: the thread `i`, but that it may be told, and all tasks with their kinds. -/
structure Later (i : Thr) (a b : State M L V) : Prop where
  thread : ∀ h, a.threads i = some h → ∃ t, b.threads i = some { h with told := t } ∧ (h.waits.isSome = true → h.told = true → t = true)
  task : ∀ t x, a.tasks t = some x → ∃ x', b.tasks t = some x' ∧ x'.kind = x.kind ∧ x'.promise = x.promise

theorem Later.refl : Later i a a := ⟨fun h hh => ⟨h.told, hh, fun _ q => q⟩, fun _ x hx => ⟨x, hx, rfl, rfl⟩⟩
theorem Later.trans {c : State M L V} (g : Later i a b) (k : Later i b c) : Later i a c := by
  refine ⟨fun h hh => ?_, fun t x hx => ?_⟩
  · obtain ⟨t, h1, q1⟩ := g.thread h hh
    obtain ⟨t', h2, q2⟩ := k.thread _ h1
    exact ⟨t', h2, fun w q => q2 w (q1 w q)⟩
  · obtain ⟨x1, h1, k1, p1⟩ := g.task t x hx
    obtain ⟨x2, h2, k2, p2⟩ := k.task t x1 h1
    exact ⟨x2, h2, k2.trans k1, p2.trans p1⟩

theorem path_later (p : Path (Official.moves P) a l b) (c : ∀ x ∈ l, Calm P x.1 x.2) (n : ∀ x ∈ l, x.2 ≠ .thread i) : Later i a b := by
  induction p with
  | nil => exact .refl
  | @cons a b' c' w l h t ih =>
    have o := moves_others (i := i) h (n _ (List.mem_cons_self ..)) (c _ (List.mem_cons_self ..))
    refine Later.trans ⟨fun x hx => ?_, o.2.1⟩ (ih (fun x hx => c x (List.mem_cons_of_mem _ hx)) fun x hx => n x (List.mem_cons_of_mem _ hx))
    obtain ⟨t, h1, q⟩ := o.1 x hx
    refine ⟨t, h1, fun w ht => ?_⟩
    rcases q with q | q
    · rw [q]; exact ht
    · rw [q]; exact w

/-- Somebody else than `w`. -/
theorem other (w : Official.Who) : ∃ i, w ≠ .thread i := by
  cases w with
  | thread j => exact ⟨j + 1, fun e => by injection e with e; exact absurd e (Nat.ne_of_lt (Nat.lt_succ_self _))⟩
  | looker => exact ⟨0, fun e => by cases e⟩
  | idle => exact ⟨0, fun e => by cases e⟩
  | new => exact ⟨0, fun e => by cases e⟩
  | back => exact ⟨0, fun e => by cases e⟩

theorem path_starting (p : Path (Official.moves P) a l b) (c : ∀ x ∈ l, Calm P x.1 x.2) (h : 0 < a.starting) (e : b.starting = 0) : ∃ x ∈ l, x.2 = .new := by
  induction p with
  | nil => omega
  | @cons a b' c' w l m t ih =>
    by_cases q : w = .new
    · exact ⟨_, List.mem_cons_self .., q⟩
    · obtain ⟨i, hi⟩ := other w
      have o := (moves_others m hi (c _ (List.mem_cons_self ..))).2.2.1 q
      obtain ⟨x, hx, h'⟩ := ih (fun x hx => c x (List.mem_cons_of_mem _ hx)) (Nat.lt_of_lt_of_le h o) e
      exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

theorem path_back (p : Path (Official.moves P) a l b) (c : ∀ x ∈ l, Calm P x.1 x.2) (n : ∀ x ∈ l, x.2 ≠ .back) : a.back ≤ b.back := by
  induction p with
  | nil => exact Nat.le_refl _
  | @cons a b' c' w l m t ih =>
    obtain ⟨i, hi⟩ := other w
    have o := (moves_others m hi (c _ (List.mem_cons_self ..))).2.2.2 (n _ (List.mem_cons_self ..))
    exact Nat.le_trans o (ih (fun x hx => c x (List.mem_cons_of_mem _ hx)) fun x hx => n x (List.mem_cons_of_mem _ hx))

theorem path_lock (p : Path (Official.moves P) a l b) (h : a.lock = some .looker) (e : b.lock = none) : ∃ x ∈ l, x.2 = .looker := by
  induction p with
  | nil => rw [h] at e; cases e
  | @cons a b' c' w l m t ih =>
    by_cases q : w = .looker
    · exact ⟨_, List.mem_cons_self .., q⟩
    · obtain ⟨x, hx, h'⟩ := ih (moves_lock m q h) e
      exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

/-! ## All others are over -/

/-- Nothing is left but the thread `i`: what `join` waits for. -/
def Joins (i : Thr) (a : State M L V) : Bool := a.allLeft && decide (a.back = 0) && (List.range (a.nextTask + 1)).all fun j => j == i || (a.threads j).isNone

/-- Then nobody else can do anything: there's no other thread, and no worker. -/
theorem joins_over {w : Official.Who} (h : Official.moves P a w = some b) (n : w ≠ .thread i) (c : Calm P a w) (j : Joins i a = true) (lk : a.lock = none) : False := by
  unfold Joins State.allLeft at j
  simp only [Bool.and_eq_true, decide_eq_true_eq] at j
  obtain ⟨⟨⟨j1, j0⟩, j2⟩, j3⟩ := j
  cases w with
  | thread k =>
    simp only [Official.moves] at h
    unfold Official.step at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, _⟩ := h
    have := List.all_eq_true.mp j3 k (List.mem_range.mpr (Nat.lt_succ_of_le c.1))
    simp only [Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at this
    rcases this with e | e
    · exact absurd (by rw [e]) n
    · rw [e] at hx; cases hx
  | looker => simp only [Official.moves] at h; unfold Official.looks at h; rw [lk] at h; simp at h
  | idle =>
    simp only [Official.moves] at h; unfold Official.comes at h
    have : a.idle = 0 := by unfold State.idle; omega
    simp [this] at h
  | new => simp only [Official.moves] at h; unfold Official.arrives at h; simp [j1] at h
  | back => simp only [Official.moves] at h; unfold Official.returns at h; simp [j2] at h

theorem path_joins (p : Path (Official.moves P) a l b) (c : ∀ x ∈ l, Calm P x.1 x.2) (n : ∀ x ∈ l, x.2 ≠ .thread i) (j : Joins i a = true) (lk : a.lock = none) : Joins i b = true := by
  cases p with
  | nil => exact j
  | cons m t => exact (joins_over m (n _ (List.mem_cons_self ..)) (c _ (List.mem_cons_self ..)) j lk).elim

/-- And nobody has the lock. -/
def Joined (i : Thr) (a : State M L V) : Bool := Joins i a && a.lock.isNone

theorem path_joined (p : Path (Official.moves P) a l b) (c : ∀ x ∈ l, Calm P x.1 x.2) (n : ∀ x ∈ l, x.2 ≠ .thread i) (e : b.lock = none) (j : Joined i a = true) : Joined i b = true := by
  unfold Joined at j ⊢
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at j ⊢
  exact ⟨path_joins p c n j.1 j.2, e⟩

/-! ## Why a thread can go on -/

/-- What a thread's step waits for beside the lock. -/
def Reason (P : Prog M L V) (fs : List (Frame L)) (m : M) (T : Tid → Option (Task L V)) (joins : Bool) : Prop := match fs with
  | .runs c l :: _ => match P.act l with
    | .mem f => (f m).isSome = true
    | .dep t _ _ _ | .phase t _ | .cancel t _ | .drop t _ => (T t).isSome = true
    | .resolve t _ _ => (T t).any (·.promise) = true
    | .join _ => joins = true
    | .retTask _ => c.isSome = true
    | _ => True
  | .adds _ t1 :: _ => (T t1).isSome = true
  | _ => True

theorem step_reason {H : Thread L} (hi : a.threads i = some H) (hw : H.waits = none) (e : (Official.moves P a (.thread i)).isSome = true) : Reason P H.frames a.mem a.tasks (Joined i a) := by
  simp only [Official.moves] at e
  unfold Official.step at e
  simp only [hi, Option.bind_eq_bind, Option.bind_some, hw] at e
  unfold Reason
  split
  · next c l fs hf =>
    simp only [hf] at e
    have there : ∀ {α : Type} {t : Tid} {f : Task L V → Option α}, ((a.tasks t).bind f).isSome = true → (a.tasks t).isSome = true := fun {α t f} h => by
      cases q : a.tasks t with | none => rw [q] at h; cases h | some _ => rfl
    cases ac : P.act l <;> simp only [ac] at e ⊢
    case mem f => cases h : f a.mem with | none => rw [h] at e; cases e | some q => rfl
    case dep t kind code k => exact there e
    case phase t k => cases h : a.tasks t with | none => rw [h] at e; cases e | some q => rfl
    case cancel t k => cases h : a.tasks t with | none => rw [h] at e; cases e | some q => rfl
    case drop t k => cases h : a.tasks t with | none => rw [h] at e; cases e | some q => rfl
    case resolve t v k => cases h : (a.tasks t).any (·.promise) with | true => rfl | false => simp [h] at e
    case join k =>
      split at e
      · next q => unfold Joined Joins; simp only [Bool.and_eq_true] at q ⊢; exact ⟨⟨⟨q.1.1.2, q.1.2⟩, q.2⟩, q.1.1.1⟩
      · cases e
    case retTask t1 => cases c with | none => cases e | some _ => rfl
  · next t t1 fs hf =>
    simp only [hf] at e
    split at e
    · cases e
    · cases h : a.tasks t1 with | none => rw [h] at e; cases e | some q => rfl
  · trivial

/-- Who waits goes on only when told. -/
theorem step_told {H : Thread L} (hi : a.threads i = some H) (hw : H.waits.isSome = true) (e : (Official.moves P a (.thread i)).isSome = true) : H.told = true := by
  obtain ⟨ts, hw⟩ := Option.isSome_iff_exists.mp hw
  simp only [Official.moves] at e
  unfold Official.step at e
  simp only [hi, Option.bind_eq_bind, Option.bind_some, hw] at e
  cases h : H.told with
  | true => rfl
  | false => simp [h] at e

/-- What a reason needs stays, but for the memory. -/
theorem Reason.later {fs : List (Frame L)} {ja jb : Bool} (r : Reason P fs a.mem a.tasks ja) (g : ∀ t x, a.tasks t = some x → ∃ x', b.tasks t = some x' ∧ x'.kind = x.kind ∧ x'.promise = x.promise)
    (j : ja = true → jb = true) (m : b.mem = a.mem ∨ ∀ c l gs f, fs = .runs c l :: gs → P.act l = .mem f → False) : Reason P fs b.mem b.tasks jb := by
  have some_ : ∀ t, (a.tasks t).isSome = true → (b.tasks t).isSome = true := fun t h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x', h', _⟩ := g t x hx; rw [h']; rfl
  unfold Reason at r ⊢
  split at r
  · next c l gs =>
    cases ac : P.act l <;> simp only [ac] at r ⊢
    case mem f =>
      rcases m with m | m
      · rw [m]; exact r
      · exact (m c l gs f rfl ac).elim
    case dep => exact some_ _ r
    case phase => exact some_ _ r
    case cancel => exact some_ _ r
    case drop => exact some_ _ r
    case resolve t v k =>
      cases hx : a.tasks t with
      | none => rw [hx] at r; cases r
      | some x => obtain ⟨x', h', _, p⟩ := g t x hx; rw [hx] at r; rw [h']; exact p.trans r
    case join => exact j r
    case retTask => exact r
  · exact some_ _ r
  · trivial

end Tasks

#print axioms Tasks.Chain.fair
#print axioms Tasks.path_joins
#print axioms Tasks.step_reason
#print axioms Tasks.Reason.later
