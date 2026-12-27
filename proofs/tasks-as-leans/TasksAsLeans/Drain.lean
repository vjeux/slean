import TasksAsLeans.Alone

/-!
# What official Lean's idle workers take at the end of a hold

`starts` takes at once what official Lean's workers take one by one: those that were made in this hold get the lock for the first time (`arrives`), others
wake up (`comes`), and each looks at the queue (`looks`).
-/

namespace Tasks.LSt
variable {M L V : Type} (P : Prog M L V)

theorem abs_raw (s : LSt M L V) : s.abs P = s.locked.raw P := rfl

/-- What official Lean counts of a thread is what slean counts of it. -/
def Shape (s : LSt M L V) : Prop := ∀ i h, s.threads i = some h →
  ((s.thread P h).any (·.worker)) = h.worker ∧ ((s.thread P h).any (·.lends)) = h.lends ∧ ((s.thread P h).any fun h => h.worker && !h.lends) = (h.worker && !h.lends)

variable {P} {s : LSt M L V} {k : Nat} {o : Option Holder}

theorem raw_count (p : Thread L → Bool) (q : LTh L → Bool) (h : ∀ i x, s.threads i = some x → (s.thread P x).any p = q x) :
    (s.raw P k o).count p = s.count q := by
  unfold State.count LSt.count
  rw [show (s.raw P k o).nextTask = s.nextTask from rfl]
  congr 2; funext i
  simp only [raw]
  cases e : s.threads i with
  | none => rfl
  | some x => exact h i x e

theorem Empty.coming (e : s.line = []) : s.coming = 0 := by unfold LSt.coming; rw [e]; rfl
theorem Empty.leaving (e : s.line = []) : s.leaving = 0 := by unfold LSt.leaving; rw [e]; rfl
theorem Empty.returning (e : s.line = []) : s.returning = 0 := by unfold LSt.returning; rw [e]; rfl

theorem raw_withTask (g : s.Shape P) (e : s.line = []) : (s.raw P k o).count (·.worker) + (s.raw P k o).back = s.withTask := by
  unfold withTask
  rw [raw_count (·.worker) (·.worker) fun i x h => (g i x h).1, Empty.coming e]; rfl

/-- Whether a place is free where `k` workers are made that haven't had the lock yet: official Lean counts them as busy. -/
def roomAt (s : LSt M L V) (k : Nat) : Bool := s.shut || decide (k + s.busy < s.max + s.returning)

theorem roomAt_zero : s.roomAt 0 = s.room := by unfold roomAt room; rw [Nat.zero_add]
theorem roomAt_none (h : s.room = false) (k : Nat) : s.roomAt k = false := by
  unfold roomAt room at *
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
  exact ⟨h.1, by omega⟩

theorem raw_room (g : s.Shape P) (e : s.line = []) : (s.raw P k o).room = s.roomAt k := by
  unfold State.room roomAt State.busy LSt.busy
  rw [raw_count (fun h => h.worker && !h.lends) (fun h => h.worker && !h.lends) fun i x h => (g i x h).2.2, Empty.coming e, Empty.leaving e, Empty.returning e]; rfl

theorem raw_idle (g : s.Shape P) (e : s.line = []) : (s.raw P k o).idle = s.made - k - s.withTask := by
  unfold State.idle
  rw [raw_withTask g e]
  simp [raw]

theorem raw_first : (s.raw P k o).first = s.first.map fun (t, s) => (t, s.raw P k o) := by
  unfold State.first LSt.first
  generalize [8, 7, 6, 5, 4, 3, 2, 1, 0] = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.findSome?_cons]
    rw [show (s.raw P k o).queue = s.queue from rfl]
    cases s.queue p with
    | nil => exact ih
    | cons t ts => rfl

/-- A thread of official Lean's is made of a thread, and of the values and kinds of tasks. -/
theorem thread_keeps {s s' : LSt M L V} (h : Keeps s s') (x : LTh L) : s'.thread P x = s.thread P x := by
  have hp : ∀ c, s'.pool c = s.pool c := fun c => by
    unfold pool kindOf
    cases c with
    | none => rfl
    | some t =>
      have := congrArg (Option.map (·.kind)) (h t)
      cases h1 : s'.tasks t <;> cases h2 : s.tasks t <;> simp_all [bare]
  unfold LSt.thread
  simp only [hp, h.val]

theorem raw_begins {t : Tid} : (s.raw P k o).begins t = (s.begins t).map fun (s, l) => (s.raw P k o, l) := by
  unfold State.begins LSt.begins
  rw [show (s.raw P k o).tasks = s.tasks from rfl]
  cases hx : s.tasks t with
  | none => rfl
  | some x => cases h : x.code with
    | none => simp [h]
    | some c =>
      have k' : Keeps s (s.setTask t { x with code := none }) := by
        have : s.begins t = some (s.setTask t { x with code := none }, c.2 (c.1.bind fun f => (s.tasks f).bind (·.val))) := by
          simp [LSt.begins, hx, h]
        exact begins_keeps this
      simp only [Option.bind_eq_bind, Option.bind_some, h]
      congr 2
      simp only [raw, State.setTask]
      congr 1; funext i
      show (s.threads i).bind _ = (s.threads i).bind _
      congr 1; funext x; exact (thread_keeps k' x).symm

theorem raw_add {t : Tid} {l : L} {b : Bool} : (s.add t l true b).raw P k o = (s.raw P k o).add t l true := by
  simp only [raw, State.add, LSt.add]
  congr 1; funext i
  simp only [upd]
  split
  · simp [LSt.thread, LFr.abs]
  · rfl

theorem raw_ownThread {t : Tid} : (s.ownThread t).raw P k o = (s.raw P k o).ownThread t := by
  simp only [raw, State.ownThread, LSt.ownThread]
  congr 1; funext i
  simp only [upd]
  split
  · simp [LSt.thread, LFr.abs]
  · rfl

theorem Shape.of (g : s.Shape P) {s' : LSt M L V} (h : Keeps s s') (e : s'.threads = s.threads) : s'.Shape P := fun i x hx => by
  rw [thread_keeps h]; exact g i x (e ▸ hx)

theorem Shape.add (g : s.Shape P) (t : Tid) (l : L) (w b : Bool) : (s.add t l w b).Shape P := fun i x hx => by
  simp only [LSt.add, upd] at hx
  split at hx
  · cases hx; simp [LSt.thread, LFr.abs]
  · exact g i x hx

theorem Shape.ownThread (g : s.Shape P) (t : Tid) : (s.ownThread t).Shape P := fun i x hx => by
  simp only [LSt.ownThread, upd] at hx
  split at hx
  · cases hx; simp [LSt.thread, LFr.abs]
  · exact g i x hx

theorem begins_threads {s s' : LSt M L V} {t : Tid} {l : L} (h : s.begins t = some (s', l)) : s'.threads = s.threads ∧ s'.queue = s.queue ∧ s'.made = s.made ∧
    s'.back = s.back ∧ s'.line = s.line ∧ s'.nextTask = s.nextTask := by
  simp only [begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, _, ⟨f, c⟩, _, h⟩ := h
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem first_is {s s' : LSt M L V} {t : Tid} (h : s.first = some (t, s')) : ∃ p ts, p ≤ 8 ∧ s.queue p = t :: ts ∧ s' = { s with queue := upd s.queue p ts } := by
  unfold first at h
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · next t' ts e =>
    cases h
    refine ⟨p, ts, ?_, e, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega

theorem first_rest {s s' : LSt M L V} {t : Tid} (h : s.first = some (t, s')) : s'.threads = s.threads ∧ s'.made = s.made ∧ s'.back = s.back ∧
    s'.line = s.line ∧ s'.nextTask = s.nextTask ∧ s'.queued + 1 = s.queued := by
  obtain ⟨p, ts, hp, e, rfl⟩ := first_is h
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [queued, upd, e] <;> omega

/-- What stands in the queue stands there once, by its priority, has its code if it's alive, and no thread. -/
def Queue (s : LSt M L V) : Prop := (∀ p, (s.queue p).Nodup ∧ ∀ t ∈ s.queue p, ∃ x, s.tasks t = some x ∧ x.kind = .queued p ∧ (x.dead = false → x.code.isSome)) ∧
  ∀ p, ∀ t ∈ s.queue p, s.threads (t + 1) = none

theorem Queue.first {s s' : LSt M L V} {t : Tid} (q : s.Queue) (h : s.first = some (t, s')) :
    s'.Queue ∧ (∀ p, t ∉ s'.queue p) ∧ ∃ x, s'.tasks t = some x ∧ (x.dead = false → x.code.isSome) := by
  obtain ⟨q, qt⟩ := q
  obtain ⟨p, ts, hp, e, rfl⟩ := first_is h
  have ⟨n, m⟩ := q p
  rw [e] at n m
  obtain ⟨x, hx, hk, hc⟩ := m t (List.mem_cons_self ..)
  refine ⟨⟨fun p' => ?_, fun p' u hu => ?_⟩, fun p' hm => ?_, x, hx, hc⟩
  · by_cases hpp : p' = p
    · subst hpp; simp only [upd, ↓reduceIte]
      exact ⟨(List.nodup_cons.mp n).2, fun t' ht => m t' (List.mem_cons_of_mem _ ht)⟩
    · simp only [upd, hpp, ↓reduceIte]; exact q p'
  · by_cases hpp : p' = p
    · subst hpp; simp only [upd, ↓reduceIte] at hu; exact qt p' u (e ▸ List.mem_cons_of_mem _ hu)
    · simp only [upd, hpp, ↓reduceIte] at hu; exact qt p' u hu
  · by_cases hpp : p' = p
    · subst hpp; simp only [upd, ↓reduceIte] at hm; exact (List.nodup_cons.mp n).1 hm
    · simp only [upd, hpp, ↓reduceIte] at hm
      obtain ⟨y, hy, hk', _⟩ := (q p').2 t hm
      rw [hx] at hy; cases hy
      rw [hk] at hk'; cases hk'; exact hpp rfl

/-- Whoever is first in the queue has no thread. -/
theorem Queue.free {s s' : LSt M L V} {t : Tid} (q : s.Queue) (h : s.first = some (t, s')) : s.threads (t + 1) = none := by
  obtain ⟨p, ts, _, e, _⟩ := first_is h; exact q.2 p t (e ▸ List.mem_cons_self ..)

/-- A thread for one that isn't in the queue. -/
theorem Queue.add {s : LSt M L V} {t : Tid} (q : s.Queue) (n : ∀ p, t ∉ s.queue p) (l : L) (w b : Bool) : (s.add t l w b).Queue := ⟨q.1, fun p u hu => by
  have : u + 1 ≠ t + 1 := fun e => n p (Nat.succ.inj e ▸ hu)
  show upd s.threads (t + 1) _ (u + 1) = none
  simp only [upd, this, ↓reduceIte]; exact q.2 p u hu⟩

theorem Queue.ownThread {s : LSt M L V} {t : Tid} (q : s.Queue) (n : ∀ p, t ∉ s.queue p) : (s.ownThread t).Queue := ⟨q.1, fun p u hu => by
  have : u + 1 ≠ t + 1 := fun e => n p (Nat.succ.inj e ▸ hu)
  show upd s.threads (t + 1) _ (u + 1) = none
  simp only [upd, this, ↓reduceIte]; exact q.2 p u hu⟩

theorem Queue.begins {s s' : LSt M L V} {t : Tid} {l : L} (q : s.Queue) (n : ∀ p, t ∉ s.queue p) (h : s.begins t = some (s', l)) : s'.Queue := by
  simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, _, ⟨f, c⟩, _, h⟩ := h
  cases h
  obtain ⟨q, qt⟩ := q
  refine ⟨fun p => ⟨(q p).1, fun t' ht => ?_⟩, qt⟩
  obtain ⟨y, hy⟩ := (q p).2 t' ht
  refine ⟨y, ?_, hy.2⟩
  have : t' ≠ t := fun e => n p (e ▸ ht)
  simp [setTask, upd, this, hy.1]

theorem count_add_le (t : Nat) (l : L) (b : Bool) (p : LTh L → Bool) : (s.add t l true b).count p ≤ s.count p + 1 := by
  unfold LSt.count
  rw [show (s.add t l true b).nextTask = s.nextTask from rfl]
  generalize s.nextTask + 1 = n
  have : ∀ n : Nat, ((List.range n).filter fun i => ((s.add t l true b).threads i).any p).length ≤
      ((List.range n).filter fun i => (s.threads i).any p).length + if (t + 1 : Nat) < n then 1 else 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.filter_append, List.length_append, List.length_append]
      by_cases e : (n : Nat) = t + 1
      · subst e
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at ih
        have : ((List.filter (fun i => ((s.add t l true b).threads i).any p) [t + 1]).length) ≤ 1 := by simp only [List.filter]; split <;> simp
        simp only [Nat.lt_add_one, ↓reduceIte]; omega
      · have e2 : (s.add t l true b).threads n = s.threads n := by simp [LSt.add, upd, e]
        have e3 : List.filter (fun i => ((s.add t l true b).threads i).any p) [n] = List.filter (fun i => (s.threads i).any p) [n] := by
          simp only [List.filter, e2]
        rw [e3]
        by_cases lt : (t + 1 : Nat) < n
        · have lt' : t + 1 < n + 1 := by omega
          simp only [lt, ↓reduceIte] at ih; simp only [lt', ↓reduceIte]; omega
        · have lt' : ¬ t + 1 < n + 1 := by omega
          simp only [lt, ↓reduceIte] at ih; simp only [lt', ↓reduceIte]; omega
  have := this n
  split at this <;> omega

theorem withTask_eq {s s' : LSt M L V} (h1 : s'.threads = s.threads) (h2 : s'.back = s.back) (h3 : s'.line = s.line) (h4 : s'.nextTask = s.nextTask) :
    s'.withTask = s.withTask := by unfold withTask count coming; rw [h1, h2, h3, h4]

/-- With nothing to do the entry changes nothing: what starts at the end of a hold has started already, and as the process ends nobody is idle. -/
def Settled (s : LSt M L V) : Prop := s.idle = 0 ∨ s.room = false ∨ (s.first = none ∧ s.shut = false)

theorem allLeave_settled {S : LSt M L V} (h : S.Settled) : S.allLeave = S := by
  unfold allLeave
  split
  · next q =>
    have i : S.idle = 0 := by
      rcases h with h | h | h
      · exact h
      · unfold room at h; rw [q] at h; simp at h
      · rw [q] at h; cases h.2
    unfold idle at i
    have : min S.made S.withTask = S.made := by omega
    rw [this]
  · rfl

/-- With nothing queued nobody is idle once those have left. -/
theorem settled_allLeave {S : LSt M L V} (h : S.first = none) : S.allLeave.Settled := by
  cases q : S.shut with
  | true =>
    left
    have e : S.allLeave = { S with made := min S.made S.withTask } := by unfold allLeave; rw [q]; rfl
    rw [e]
    show min S.made S.withTask - S.withTask = 0
    omega
  | false =>
    have e : S.allLeave = S := by unfold allLeave; rw [q]; rfl
    rw [e]; exact .inr (.inr ⟨h, q⟩)

theorem starts_settled (S : LSt M L V) (h : S.Settled) : starts.go S.queued S = S := by
  cases hq : S.queued with
  | zero => exact allLeave_settled h
  | succ n =>
    unfold starts.go
    rcases id h with h1 | h1 | h1
    · simp [h1]
    · simp [h1]
    · rw [h1.1]; split
      · rfl
      · exact allLeave_settled h

theorem starts_leaves : ∀ (n : Nat) {s : LSt M L V}, s.queued ≤ n → s.Queue → (starts.go n s).Settled
  | 0, s, q, _ => by
    refine settled_allLeave ?_
    cases h : s.first with
    | none => rfl
    | some b => have := (first_rest (s' := b.2) (t := b.1) h).2.2.2.2.2; omega
  | n + 1, s, q, qu => by
    unfold starts.go
    split
    · next h =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      exact h.elim .inl fun h => .inr (.inl h)
    · cases hf : s.first with
      | none => exact settled_allLeave hf
      | some b =>
        obtain ⟨t, s1⟩ := b
        have q1 := (first_rest hf).2.2.2.2.2
        obtain ⟨qu1, nq, x, hx, hc⟩ := qu.first hf
        dsimp only
        split
        · exact starts_leaves n (by omega) qu1
        · next hd =>
          cases hb : s1.begins t with
          | none =>
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hc (by simpa [hx] using hd))
            simp [begins, hx, hy] at hb
          | some b =>
            obtain ⟨s2, l⟩ := b
            refine starts_leaves n ?_ ((qu1.begins nq hb : s2.Queue).add (fun p => by rw [(begins_threads hb).2.1]; exact nq p) l true false)
            show s2.queued ≤ n
            have : s2.queued = s1.queued := by unfold queued; rw [(begins_threads hb).2.1]
            omega

/-- Nobody comes where nobody is idle, or no place is free, or nothing is queued and the process goes on. -/
theorem raw_quiet (g : s.Shape P) (e : s.line = []) (h : s.made - k - s.withTask = 0 ∨ s.roomAt k = false ∨ (s.first = none ∧ s.shut = false)) :
    Official.comes (s.raw P k o) = none := by
  unfold Official.comes
  rw [raw_idle g e, raw_room g e, raw_first]
  have c2 : (s.raw P k o).shut = s.shut := rfl
  rcases h with h | h | h <;> simp [h, c2]

theorem Settled.quiet (g : s.Shape P) (e : s.line = []) (h : s.Settled) : Official.comes (s.raw P) = none :=
  raw_quiet g e (by unfold Settled idle at h; rw [roomAt_zero]; simpa using h)

/-- Nobody who has a thread is taken from the queue. -/
theorem Queue.calm (q : s.Queue) : Calm P (s.raw P k o) .looker := fun t b h => by
  rw [raw_first] at h
  cases hf : s.first with
  | none => rw [hf] at h; cases h
  | some a =>
    rw [hf] at h; cases h
    show (s.threads (_ + 1)).bind _ = none
    rw [q.free (s' := a.2) (t := a.1) hf]; rfl

/-- One that has the lock and finds nothing, or no place, gives it back. -/
theorem looks_back (g : s.Shape P) (e : s.line = []) (h : s.roomAt k = false ∨ (s.first = none ∧ s.shut = false)) :
    Official.moves P (s.raw P k (some .looker)) .looker = some (s.raw P k none) := by
  simp only [Official.moves, Official.looks, raw_room g e, raw_first]
  rcases h with h | h
  · simp [h, raw, State.frees]
  · cases hr : s.roomAt k <;> simp [h, raw, State.frees, State.leaves]

/-- As the process ends, one that finds nothing leaves for good. -/
theorem looks_leaves (g : s.Shape P) (e : s.line = []) (h : s.first = none) (q : s.shut = true) :
    Official.moves P (s.raw P k (some .looker)) .looker = some (({ s with made := s.made - 1 } : LSt M L V).raw P k none) := by
  have rm : s.roomAt k = true := by unfold roomAt; rw [q]; rfl
  simp only [Official.moves, Official.looks, raw_room g e, raw_first, rm, h]
  simp [raw, State.frees, State.leaves, q]
  rfl

/-- A new worker has the lock for the first time. -/
theorem new_arrives : Official.moves P (s.raw P (k + 1) none) .new = some (s.raw P k (some .looker)) := by
  simp [Official.moves, Official.arrives, raw]

theorem first_empty : s.first = none ↔ ∀ p ∈ [8, 7, 6, 5, 4, 3, 2, 1, 0], s.queue p = [] := by
  unfold first
  rw [List.findSome?_eq_none_iff]
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · have := h p hp
    cases q : s.queue p with
    | nil => rfl
    | cons t ts => rw [q] at this; cases this
  · rw [h p hp]
theorem first_none {a b : LSt M L V} (h : b.queue = a.queue) (n : a.first = none) : b.first = none := first_empty.mpr fun p hp => by rw [h]; exact first_empty.mp n p hp

/-- **As the process ends with nothing queued, all who have no task leave,** one after the other: those that are idle first, then those that haven't had the lock yet. -/
theorem all_leave : ∀ (d : Nat) (s : LSt M L V), s.made - s.withTask = d → s.Shape P → s.Queue → s.line = [] → s.first = none → s.shut = true → ∀ k,
    (k ≤ d → Follows P (s.raw P k none) (s.allLeave.raw P)) ∧ (k + 1 ≤ d → Follows P (s.raw P k (some .looker)) (s.allLeave.raw P))
  | 0, s, hd, _, _, _, h, q, k => by
    refine ⟨fun hk => ?_, fun hk => by omega⟩
    have : k = 0 := by omega
    subst this
    have st : s.Settled := .inl hd
    rw [allLeave_settled st]; exact .refl
  | d + 1, s, hd, g, qu, e, h, q, k => by
    let s' : LSt M L V := { s with made := s.made - 1 }
    have r1 : s'.allLeave = s.allLeave := by
      have e1 : s'.allLeave = { s with made := min (s.made - 1) s.withTask } := by unfold allLeave; rw [show s'.shut = s.shut from rfl, q]; rfl
      have e2 : s.allLeave = { s with made := min s.made s.withTask } := by unfold allLeave; rw [q]; rfl
      rw [e1, e2]; congr 1; omega
    have ih := all_leave d s' (by show s.made - 1 - s.withTask = d; omega) g qu e (first_none (a := s) rfl h) q
    have two : ∀ k, k + 1 ≤ d + 1 → Follows P (s.raw P k (some .looker)) (s.allLeave.raw P) := fun k hk =>
      .step (k := qu.calm) .looker (looks_leaves g e h q) (.inr (comes_locked rfl)) (r1 ▸ (ih k).1 (by omega))
    refine ⟨fun hk => ?_, two k⟩
    by_cases i : s.made - k - s.withTask = 0
    · cases k with
      | zero => omega
      | succ k => exact .step .new new_arrives (.inr (raw_quiet g e (.inl i))) (two k (by omega))
    · refine .step .idle (b := s.raw P k (some .looker)) ?_ (.inl rfl) (two k (by omega))
      have i0 : (s.raw P k none).idle = s.made - k - s.withTask := raw_idle g e
      have c2 : (s.raw P k none).shut = true := q
      have i1 : 0 < s.made - k - s.withTask := by omega
      have rm : s.roomAt k = true := by unfold roomAt; rw [q]; rfl
      simp only [Official.moves, Official.comes, i0, raw_room g e, rm, c2]
      simp [raw, i1, q]

/-- That's what happens at the end of each hold by then. -/
theorem starts_end (h : s.first = none) (_q : s.shut = true) : ∀ n, starts.go n s = s.allLeave
  | 0 => rfl
  | n + 1 => by
    unfold starts.go; rw [h]; split
    · next i =>
      refine (allLeave_settled ?_).symm
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at i
      exact i.imp id .inl
    · rfl
theorem goes_on (n : ¬ (s.first = none ∧ s.shut = true)) (h : s.first = none) : s.first = none ∧ s.shut = false :=
  ⟨h, by cases q : s.shut with | false => rfl | true => exact absurd ⟨h, q⟩ n⟩

/-- A worker without a task has the lock, or nobody does, and `k` others haven't had it yet: official Lean goes on to where `starts` goes. Whoever is idle comes
first; where the new ones leave no place, one of them has the lock next, and is one less that counts as busy. -/
theorem drain : ∀ (n : Nat) (s : LSt M L V), s.queued ≤ n → s.Shape P → s.Queue → s.line = [] → ∀ k,
    (k ≤ s.made - s.withTask → Follows P (s.raw P k none) ((starts.go n s).raw P)) ∧
    (k + 1 ≤ s.made - s.withTask → Follows P (s.raw P k (some .looker)) ((starts.go n s).raw P)) := by
  intro n
  induction n with
  | zero =>
    intro s q g qu e
    have h : s.first = none := by
      cases h : s.first with
      | none => rfl
      | some b => have := (first_rest (s' := b.2) (t := b.1) h).2.2.2.2.2; omega
    cases hs : s.shut with
    | true => exact fun k => all_leave _ s rfl g qu e h hs k
    | false =>
      have h' : s.first = none ∧ s.shut = false := ⟨h, hs⟩
      have all : ∀ k, Follows P (s.raw P k none) (s.raw P) ∧ Follows P (s.raw P k (some .looker)) (s.raw P) := fun k => by
        induction k with
        | zero => exact ⟨.refl, .one (k := qu.calm) .looker (looks_back g e (.inr h')) (.inr (comes_locked rfl))⟩
        | succ k ih =>
          have a : Follows P (s.raw P (k + 1) none) (s.raw P) := .step .new new_arrives (.inr (raw_quiet g e (.inr (.inr h')))) ih.2
          exact ⟨a, .step (k := qu.calm) .looker (looks_back g e (.inr h')) (.inr (comes_locked rfl)) a⟩
      have r0 : starts.go 0 s = s := allLeave_settled (.inr (.inr h'))
      rw [r0]
      exact fun k => ⟨fun _ => (all k).1, fun _ => (all k).2⟩
  | succ n ih =>
    intro s q g qu e
    by_cases end_ : s.first = none ∧ s.shut = true
    · rw [starts_end end_.1 end_.2]; exact fun k => all_leave _ s rfl g qu e end_.1 end_.2 k
    have on_ := goes_on end_
    -- one has the lock, and there's a place and a task
    have takes : ∀ k, k + 1 ≤ s.made - s.withTask → s.roomAt k = true → s.first.isSome = true → Follows P (s.raw P k (some .looker)) ((starts.go (n + 1) s).raw P) := fun k hk hr hs => by
      unfold starts.go
      have hi : s.idle ≠ 0 := by unfold idle; omega
      have hr0 : s.room = true := by
        cases h : s.room with
        | true => rfl
        | false => rw [roomAt_none h k] at hr; cases hr
      cases hf : s.first with
      | none => rw [hf] at hs; cases hs
      | some b =>
        obtain ⟨t, s1⟩ := b
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := first_rest hf
        have g1 := g.of (.of_tasks (first_tasks hf)) h1
        have w1 := withTask_eq h1 h3 h4 h5
        obtain ⟨qu1, nq, x, hx, hc⟩ := qu.first hf
        simp only [hi, hr0, Bool.not_true, decide_false, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
        cases hd : (s1.tasks t).any (·.dead) with
        | true =>
          simp only [↓reduceIte]
          refine .step (k := qu.calm) .looker (b := s1.raw P k (some .looker)) ?_ (.inr (comes_locked rfl)) ((ih s1 (by omega) g1 qu1 (h4.trans e) k).2 (by omega))
            (first_there (i := 0) hf).2
          simp only [Official.moves, Official.looks, raw_room g e, raw_first, hr, hf]
          simp [raw] at hd ⊢
          simp [hd]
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
            refine .step (k := qu.calm) .looker (b := (s2.add t l true false).raw P k none) ?_ (.inr (comes_locked rfl))
              ((ih (s2.add t l true false) (by show s2.queued ≤ n; unfold queued at h6 q ⊢; rw [b2]; omega) g2
                ((qu1.begins nq hb : s2.Queue).add (fun p => by rw [(begins_threads hb).2.1]; exact nq p) l true false) (b5.trans (h4.trans e)) k).1
                (by show k ≤ s2.made - _; omega))
              ((begins_there (i := 0) hb).2.trans (first_there (i := 0) hf).2)
            have hd' : ((s1.raw P k (some .looker)).tasks t).any (·.dead) = false := hd
            simp only [Official.moves, Official.looks, raw_room g e, raw_first, hr, hf, Option.map_some, hd', raw_begins, hb]
            simp [raw_add, State.frees]
            simp [raw, State.add]
    -- nobody has it: `B` is what's known for one new worker less
    have none_ : ∀ k, (∀ k', k = k' + 1 → k' + 1 ≤ s.made - s.withTask → Follows P (s.raw P k' (some .looker)) ((starts.go (n + 1) s).raw P)) → k ≤ s.made - s.withTask →
        Follows P (s.raw P k none) ((starts.go (n + 1) s).raw P) := fun k B hk => by
      by_cases hi : s.made - k - s.withTask = 0 ∨ s.roomAt k = false ∨ s.first = none
      · have q0 := raw_quiet (P := P) (k := k) (o := none) g e (hi.imp id (·.imp id on_))
        cases k with
        | succ k => exact .step .new new_arrives (.inr q0) (B k rfl hk)
        | zero =>
          have : starts.go (n + 1) s = s := by
            unfold starts.go
            rcases hi with h | h | h
            · have : s.idle = 0 := by unfold idle; simpa using h
              simp [this]
            · rw [roomAt_zero] at h; simp [h]
            · rw [h]; split
              · rfl
              · exact allLeave_settled (.inr (.inr (on_ h)))
          rw [this]; exact .refl
      · have i1 : 0 < s.made - k - s.withTask := by omega
        have hr : s.roomAt k = true := by cases h : s.roomAt k with | true => rfl | false => exact absurd (.inr (.inl h)) hi
        have hs : s.first.isSome = true := by
          cases h : s.first with
          | some _ => rfl
          | none => exact absurd (.inr (.inr h)) hi
        have hs' : (s.raw P k none).first.isSome = true := by rw [raw_first]; cases h : s.first <;> simp_all
        refine .step .idle (b := s.raw P k (some .looker)) ?_ (.inl rfl) (takes k (by omega) hr hs)
        have i0 : (s.raw P k none).idle = s.made - k - s.withTask := raw_idle g e
        simp only [Official.moves, Official.comes, i0, raw_room g e, hr, hs']
        simp [raw, i1]
    have looker : ∀ k, (k ≤ s.made - s.withTask → Follows P (s.raw P k none) ((starts.go (n + 1) s).raw P)) → k + 1 ≤ s.made - s.withTask →
        Follows P (s.raw P k (some .looker)) ((starts.go (n + 1) s).raw P) := fun k A hk => by
      by_cases h : s.roomAt k = true ∧ s.first.isSome = true
      · exact takes k hk h.1 h.2
      · refine .step (k := qu.calm) .looker (looks_back g e ?_) (.inr (comes_locked rfl)) (A (by omega))
        cases h1 : s.roomAt k with
        | false => exact .inl rfl
        | true =>
          cases h2 : s.first with
          | none => exact .inr ⟨rfl, (on_ h2).2⟩
          | some b => exact absurd ⟨h1, by rw [h2]; rfl⟩ h
    intro k
    induction k with
    | zero =>
      have A := none_ 0 fun _ e => by cases e
      exact ⟨A, looker 0 A⟩
    | succ k ihk =>
      have A := none_ (k + 1) fun k' e => by cases e; exact ihk.2
      exact ⟨A, looker (k + 1) A⟩

end Tasks.LSt

#print axioms Tasks.LSt.drain
