import TasksAsLeans.Next

/-!
# A step that the line doesn't see

`Hides`: the thread `i` goes on, a few tasks change that aren't in the line or the queue, a new one may be there. `Hides.locked`: to work the line off before or
after it is the same. So official Lean's step is asked in the state with the line worked off, where slean's is `tr` of it.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- The thread `i` is another one now, all others are as they were. -/
def at1 (i : Thr) (h : Option (LTh L)) : Thr → Option (LTh L) → Option (LTh L) := fun j y => if j = i then h else y

/-- `φ` changes tasks and `i` is `h` now, `β` workers more come for the lock. Nobody else becomes a worker, or stops being one, and nobody gets a place back. -/
structure Hides (s : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) (i : Thr) (h : Option (LTh L)) (ext : List Entry) (δ β : Nat) : Prop where
  thread : ∃ h0, s.threads i = some h0 ∧ (h.any (·.lends)).toNat = h0.lends.toNat + (ext.filter (·.waits)).length ∧
    (h.any (·.worker)).toNat + β + (ext.filter (·.settle)).length = h0.worker.toNat ∧
    (h.any fun y => y.worker && !y.lends).toNat + β + (ext.filter (·.settle)).length + (ext.filter (·.waits)).length = (h0.worker && !h0.lends).toNat
  no : ∀ t, s.Has t → φ t none = none
  yes : ∀ t, s.Has t → ∀ x, ∃ y, φ t (some x) = some y ∧ y.kind = x.kind ∧ y.dead = x.dead ∧ y.code = x.code ∧ φ t (some { x with code := none }) = some { y with code := none }
  plain : Plain φ
  /-- What has a value keeps it. -/
  val : ∀ t x, s.tasks t = some x → x.val.isSome = true → (φ t (some x)).bind (·.val) = x.val
  /-- Nobody gets a place back. -/
  places : (ext.map (·.places)).sum = 0

theorem tr_counts {lim : List Tid} (g : s.GoodAt P lim loc) {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {ext : List Entry} {δ β : Nat} {m : M → M}
    {h0 : LTh L} (hi : s.threads i = some h0) (p : LTh L → Bool) : (s.tr φ (at1 i h) m ext δ β).count p + ((s.threads i).any p).toNat = s.count p + (h.any p).toNat := by
  have il : i < s.nextTask + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt fun c => by have := g.threads i c; rw [hi] at this; cases this)
  have a := count_set (fun j => (s.threads j).any p) i (h.any p) (s.nextTask + 1) il
  have ex : (fun j => ((s.tr φ (at1 i h) m ext δ β).threads j).any p) = fun j => if j = i then h.any p else (s.threads j).any p := by
    funext j; show (at1 i h j (s.threads j)).any p = _
    unfold at1; split <;> rfl
  have b : (s.tr φ (at1 i h) m ext δ β).count p = ((List.range (s.nextTask + 1)).filter fun j => if j = i then h.any p else (s.threads j).any p).length := by
    unfold count; rw [ex]
    show ((List.range (s.nextTask + δ + 1)).filter _).length = _
    -- a new task has no thread yet
    clear ex a hi
    induction δ with
    | zero => rfl
    | succ δ ih =>
      rw [show s.nextTask + (δ + 1) + 1 = (s.nextTask + δ + 1) + 1 from rfl, List.range_succ, List.filter_append, List.length_append, ih]
      have n : s.nextTask + δ + 1 ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le il (Nat.succ_le_succ (Nat.le_add_right _ _)))
      have z : s.threads (s.nextTask + δ + 1) = none := g.threads _ (Nat.lt_succ_of_le (Nat.le_add_right _ _))
      simp [n, z]
  rw [b]; exact a

theorem Hides.counts (g : s.GoodAt P [] loc) {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {ext : List Entry} {δ β : Nat} {m : M → M}
    (d : s.Hides φ i h ext δ β) (p : LTh L → Bool) : (s.tr φ (at1 i h) m ext δ β).count p + ((s.threads i).any p).toNat = s.count p + (h.any p).toNat := by
  obtain ⟨h0, hi, _⟩ := d.thread; exact tr_counts g hi p

theorem Hides.sees (g : s.GoodAt P [] loc) {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {ext : List Entry} {δ β : Nat} {m : M → M}
    (d : s.Hides φ i h ext δ β) : s.Sees φ (at1 i h) m ext δ β s.Has := by
  have cn := fun p => d.counts (m := m) g p
  obtain ⟨h0, hi, w1, w2, w3⟩ := d.thread
  refine ⟨fun p t ht => .inl ⟨p, ht⟩, fun t a x f c hx hc => ?_, ?_, ?_, ?_, fun t a => ?_, fun t a => (g.has_thread a).2⟩
  · rcases g.from_ a hx hc with v | v
    · unfold LSt.has at v
      cases hf : s.tasks f with
      | none => rw [hf] at v; cases v
      | some y => rw [hf] at v; exact d.val f y hf v
    · have := g.dead t x hx v; rw [hc] at this; cases this
  · have := cn (·.lends)
    rw [hi] at this; simp only [Option.any_some] at this
    rw [d.places]; omega
  · have := cn (·.worker)
    rw [hi] at this; simp only [Option.any_some] at this
    unfold withTask coming
    show _ + (s.back + β) + ((s.line ++ ext).filter _).length = _
    rw [List.filter_append, List.length_append]; omega
  · have := cn (fun y => y.worker && !y.lends)
    rw [hi] at this; simp only [Option.any_some] at this
    unfold busy coming
    rw [leaving_tr, d.places]
    show _ + (s.back + β) + ((s.line ++ ext).filter _).length + _ = _
    rw [List.filter_append, List.length_append]; omega
  · have n : t + 1 ≠ i := fun e => by have := (g.has_thread a).1; rw [e, hi] at this; cases this
    simp [at1, n]

/-- **To work the line off before such a step or after it is the same.** -/
theorem Hides.locked (g : s.GoodAt P [] loc) {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {ext : List Entry} {δ β : Nat} {m : M → M}
    (d : s.Hides φ i h ext δ β) : (s.tr φ (at1 i h) m ext δ β).locked = locked.go ext (s.locked.tr φ (at1 i h) m ext δ β) := by
  obtain ⟨h0, hi, _⟩ := d.thread
  refine locked_tr ⟨d.no, d.yes, fun t a l w b => ?_, fun t a => ?_⟩ d.plain (d.sees g) fun e he t ht => .inr ⟨e, he, ht⟩ <;>
  · have n : t + 1 ≠ i := fun e => by have := (g.has_thread a).1; rw [e, hi] at this; cases this
    simp [at1, n]

/-- What's in the line starts what it would have started. -/
theorem Hides.past (g : s.GoodAt P [] loc) {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {ext : List Entry} {δ β : Nat} {m : M → M}
    (d : s.Hides φ i h ext δ β) {j : Thr} (nj : j ≠ i) : Past j s (s.tr φ (at1 i h) m ext δ β) := by
  obtain ⟨h0, hi, _⟩ := d.thread
  refine ⟨φ, at1 i h, m, ext, δ, β, s.Has, rfl, ⟨d.no, d.yes, fun t a l w b => ?_, fun t a => ?_⟩, d.plain, d.sees g, fun e he t ht => .inr ⟨e, he, ht⟩, fun h => by simp [at1, nj]⟩ <;>
  · have n : t + 1 ≠ i := fun e => by have := (g.has_thread a).1; rw [e, hi] at this; cases this
    simp [at1, n]

/-- Nothing could start after it either, if nothing is handed in. -/
theorem Hides.settled (g : s.GoodAt P [] loc) {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {δ β : Nat} {m : M → M}
    (d : s.Hides φ i h [] δ β) (st : s.Settled) : (s.tr φ (at1 i h) m [] δ β).Settled := st.tr (d.sees g).withTask (d.sees g).busy

/-- **A thread that has nothing to do with the step is the same thread of official Lean's,** where what had a value has it still. -/
theorem GoodAt.sameThread {lim : List Tid} (g : s.GoodAt P lim loc) {s' : LSt M L V} {t0 : Option Tid} (later : TLater s.tasks s'.tasks t0)
    (val : ∀ t x, s.tasks t = some x → x.val.isSome = true → (s'.tasks t).bind (·.val) = x.val) {j : Thr} {h : LTh L} (hj : s.threads j = some h) :
    s'.thread P h = s.thread P h := by
  have w := (g.thread j h hj).waits
  unfold WaitsOk at w
  cases hw : h.waits with
  | none => unfold LSt.thread; dsimp only; rw [hw]
  | some ts =>
    rw [hw] at w
    obtain ⟨c, l, fs, hf, ht, w⟩ := w
    have e1 : h.frames.filterMap LFr.abs = .runs c l :: fs.filterMap LFr.abs := by rw [hf]; rfl
    have hp : s'.pool c = s.pool c := later.pool fun u hc => by
      obtain ⟨y, hy, _⟩ := g.task u _ (g.runs_there hj (by rw [hf, hc]; simp [running])); simp [hy]
    unfold LSt.thread
    dsimp only
    rw [hw, e1]
    simp only [hp]
    cases hl0 : (h.lends || h.asked) with
    | true => rfl
    | false =>
      have hl : h.lends = false := by cases h1 : h.lends <;> simp [h1] at hl0 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases w with ⟨u, k, a, rfl, _, p2⟩ | ⟨⟨k, a⟩, _⟩
      · rw [a]
        cases hpc : s.pool c with
        | false => rfl
        | true =>
          have hv : Table.has s.tasks u = true := by
            have := ht (p2 hl hpc)
            simp only [List.any_cons, List.any_nil, Bool.or_false] at this
            exact this
          unfold Table.has at hv
          cases hx : s.tasks u with
          | none => rw [hx] at hv; cases hv
          | some x =>
            rw [hx] at hv
            have e2 : ((s'.tasks u).bind (·.val)) = ((some x : Option (Task L V)).bind (·.val)) := val u x hx hv
            simp only [e2, hx]
      · rw [a]
        cases s.pool c <;> rfl

/-- What official Lean's state is after such a step, with the line worked off. -/
theorem raw_at1 (S : LSt M L V) {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {δ β : Nat} {k : Nat} {o : Option Holder}
    (same : ∀ j y, j ≠ i → S.threads j = some y → (S.tr φ (at1 i h) id [] δ β).thread P y = S.thread P y) :
    (S.tr φ (at1 i h) id [] δ β).raw P k o = { S.raw P k o with
      tasks := fun d => φ d (S.tasks d), nextTask := S.nextTask + δ, back := S.back + β
      threads := upd (S.raw P k o).threads i (h.bind ((S.tr φ (at1 i h) id [] δ β).thread P)) } := by
  have e : ((S.tr φ (at1 i h) id [] δ β).raw P k o).threads = upd (S.raw P k o).threads i (h.bind ((S.tr φ (at1 i h) id [] δ β).thread P)) := by
    funext j
    show (at1 i h j (S.threads j)).bind _ = _
    simp only [at1, upd]
    split
    · rfl
    · next n =>
      show _ = (S.threads j).bind _
      cases hj : S.threads j with
      | none => rfl
      | some y => exact same j y n hj
  have : (S.tr φ (at1 i h) id [] δ β).raw P k o = { (S.tr φ (at1 i h) id [] δ β).raw P k o with
    threads := upd (S.raw P k o).threads i (h.bind ((S.tr φ (at1 i h) id [] δ β).thread P)) } := by rw [← e]
  rw [this]
  rfl

end Tasks.LSt

#print axioms Tasks.LSt.Hides.locked
#print axioms Tasks.LSt.Hides.settled
#print axioms Tasks.LSt.GoodAt.sameThread
#print axioms Tasks.LSt.raw_at1
