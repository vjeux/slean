import TasksAsLeans.Drain

/-!
# What official Lean does with those that an end sets free, one by one

`hands` is the loop of `resolve_core` with the lock held: for each task without `sync` official Lean's `enqueue_core` does what `hand` does. The one
difference: whether a new worker is made is asked before each task there and once for all here. That's the same, since nobody becomes idle in a hold, and a
worker that's made isn't idle before it has the lock (`starting`).
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {k : Nat} {o : Option Holder}

/-- `a`, where the thread `i` is at `F` and `lk` has the lock. -/
def on (a : State M L V) (i : Thr) (F : List (Frame L)) (w : Bool) (lk : Option Holder) : State M L V :=
  { a with lock := lk, threads := upd a.threads i (if F.isEmpty then none else some { frames := F, worker := w }) }

/-- Official Lean's thread `i` stands in the loop of `resolve_core`, with `ts` left. -/
abbrev handing (a : State M L V) (i : Thr) (ts : List Tid) (below : List (Frame L)) (w : Bool) (lk : Option Holder := some (.thread i)) : State M L V :=
  on a i (.hands ts :: below) w lk

/-- The thread `i` has the lock, or it's free and no worker could come for it. -/
def Mine (a : State M L V) (i : Thr) (w : Bool) (lk : Option Holder) : Prop :=
  lk = some (.thread i) ∨ (lk = none ∧ Official.comes (on a i [.hands []] w none) = none)

/-- Whether a worker could come goes by the lock, the queue and the counts. -/
theorem comes_same {a b : State M L V} (h1 : b.lock = a.lock) (h2 : b.queue = a.queue) (h3 : b.made = a.made ∧ b.starting = a.starting ∧ b.back = a.back)
    (h4 : b.max = a.max ∧ b.shut = a.shut ∧ b.nextTask = a.nextTask)
    (h5 : ∀ j, (b.threads j).any (·.worker) = (a.threads j).any (·.worker))
    (h6 : ∀ j, (b.threads j).any (fun h => h.worker && !h.lends) = (a.threads j).any (fun h => h.worker && !h.lends)) :
    (Official.comes b).isNone = (Official.comes a).isNone := by
  have i : b.idle = a.idle := by unfold State.idle State.count; rw [h3.1, h3.2.1, h3.2.2, h4.2.2]; simp only [h5]
  have m : b.room = a.room := by unfold State.room State.busy State.count; rw [h4.1, h4.2.1, h3.2.1, h3.2.2, h4.2.2]; simp only [h6]
  have f : ∀ ps : List Nat, (ps.findSome? fun p => match b.queue p with | [] => none | t :: ts => some (t, { b with queue := upd b.queue p ts })).isSome =
      (ps.findSome? fun p => match a.queue p with | [] => none | t :: ts => some (t, { a with queue := upd a.queue p ts })).isSome := fun ps => by
    rw [h2]
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.findSome?_cons]
      cases a.queue p with
      | nil => exact ih
      | cons t ts => rfl
  have f' : b.first.isSome = a.first.isSome := f _
  unfold Official.comes
  rw [h1, h4.2.1, i, m, f']
  split <;> rfl

theorem on_is {a : State M L V} {i : Thr} {F : List (Frame L)} (h : F ≠ []) (w : Bool) (lk : Option Holder) :
    on a i F w lk = { a with lock := lk, threads := upd a.threads i (some { frames := F, worker := w }) } := by
  cases F with
  | nil => exact absurd rfl h
  | cons f fs => rfl

/-- In the loop of `resolve_core`: whoever is handed on has no thread. -/
theorem on_calm {a : State M L V} {i : Thr} {ts : List Tid} {below : List (Frame L)} {w : Bool} {lk : Option Holder} (il : i ≤ a.nextTask) (n : ∀ t, ts.head? = some t → t + 1 = i ∨ a.threads (t + 1) = none) :
    Calm P (on a i (.hands ts :: below) w lk) (.thread i) := ⟨il, fun h hh _ => by
  have : (on a i (.hands ts :: below) w lk).threads i = some { frames := .hands ts :: below, worker := w } := by simp [on, upd]
  rw [this] at hh; cases hh
  cases ts with
  | nil => trivial
  | cons t rest =>
    rcases n t rfl with h | h
    · exact .inl h
    · by_cases e : t + 1 = i
      · exact .inl e
      · right; show upd a.threads i _ (t + 1) = none
        simp only [upd, e, ↓reduceIte]; exact h⟩

theorem Mine.quiet {a : State M L V} {i : Thr} {w : Bool} {lk : Option Holder} (h : Mine a i w lk) {F : List (Frame L)} (n : F ≠ []) :
    Official.comes (on a i F w lk) = none := by
  rcases h with rfl | ⟨rfl, h⟩
  · exact comes_locked rfl
  · rw [← Option.isNone_iff_eq_none] at h ⊢
    have any : ∀ (p : Thread L → Bool), (∀ G, p { frames := G, worker := w } = p { frames := F, worker := w }) → ∀ j,
        ((on a i F w none).threads j).any p = ((on a i [.hands []] w none).threads j).any p := fun p hp j => by
      rw [on_is n, on_is (List.cons_ne_nil _ _)]
      simp only [upd]
      split
      · simp only [Option.any_some]; exact (hp _).symm
      · rfl
    exact (comes_same (a := on a i [.hands []] w none) (b := on a i F w none) rfl rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (any _ fun _ => rfl) (any _ fun _ => rfl)).trans h

theorem on_worker {a : State M L V} {i : Thr} {F : List (Frame L)} (h : F ≠ []) (w : Bool) (lk : Option Holder) :
    ((on a i F w lk).threads i).any (·.worker) = w := by rw [on_is h]; simp [upd]

/-- Who counts as idle for `enqueue_core` in a hold: with `k` made in it, as many as when it began. -/
theorem none_iff (_e : s.line = []) : s.none_ false = decide (s.idle = 0) := by
  unfold none_ idle
  simp only [ Bool.toNat_false, Nat.add_zero]
  congr 1; apply propext; omega

theorem hand_live {t : Tid} {x : Task L V} {p : Nat} {new late : Bool} (hx : s.tasks t = some x) (hd : x.dead = false ∨ late = true) (hk : x.kind = .queued p) :
    s.hand new t late = { s.one new (s.max + s.lent) with queue := upd s.queue p (s.queue p ++ [t]) } := by
  unfold hand; rcases hd with hd | hd <;> simp [hx, hd, hk, Kind.isQueued]

/-- One more or one less in a list of numbers. -/
theorem count_set (f : Nat → Bool) (i : Nat) (b : Bool) : ∀ n : Nat, i < n →
    ((List.range n).filter fun j => if j = i then b else f j).length + (f i).toNat = ((List.range n).filter f).length + b.toNat
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [List.range_succ, List.filter_append, List.length_append]
    have small : ∀ m : Nat, m ≤ i → ((List.range m).filter fun j => if j = i then b else f j) = (List.range m).filter f := fun m hm => by
      refine List.filter_congr fun x hx => ?_
      have : x ≠ i := by have := List.mem_range.mp hx; omega
      simp [this]
    by_cases e : n = i
    · subst e
      rw [small n (Nat.le_refl _)]
      cases b <;> cases hf : f n <;> simp [hf]
    · have ih := count_set f i b n (by omega)
      cases hf : f n <;> simp [e, hf] <;> omega

/-- The thread `i`, a worker's if `w`, counts in `s` already, or it doesn't and is one that comes (`se`). -/
def Aside (s : LSt M L V) (i : Thr) (w se : Bool) : Prop :=
  i ≤ s.nextTask ∧ ((s.threads i).any (·.worker)).toNat + se.toNat = w.toNat ∧ (s.threads i).any (·.lends) = false

theorem count_over (a : State M L V) (p : Thread L → Bool) (i : Nat) (h : Thread L) (hi : i ≤ a.nextTask) :
    ({ a with threads := upd a.threads i (some h) } : State M L V).count p + ((a.threads i).any p).toNat = a.count p + (p h).toNat := by
  have := count_set (fun j => (a.threads j).any p) i (p h) (a.nextTask + 1) (by omega)
  have e : (fun j => (upd a.threads i (some h) j).any p) = fun j => if j = i then p h else (a.threads j).any p := by
    funext j; simp only [upd]; split <;> rfl
  unfold State.count
  show ((List.range (a.nextTask + 1)).filter fun j => (upd a.threads i (some h) j).any p).length + _ = _
  rw [e]; exact this

theorem shape_any (g : s.Shape P) (i : Thr) : ((s.threads i).bind (s.thread P)).any (·.worker) = (s.threads i).any (·.worker) ∧
    ((s.threads i).bind (s.thread P)).any (·.lends) = (s.threads i).any (·.lends) := by
  cases h : s.threads i with
  | none => exact ⟨rfl, rfl⟩
  | some x => exact ⟨(g i x h).1, (g i x h).2.1⟩

theorem on_counts (g : s.Shape P) (e : s.line = []) {i : Thr} {w se : Bool} (n : s.Aside i w se) {F : List (Frame L)} (h : F ≠ []) (lk : Option Holder) :
    (on (s.raw P k o) i F w lk).count (·.worker) + (on (s.raw P k o) i F w lk).back = s.withTask + se.toNat ∧
    (on (s.raw P k o) i F w lk).lent = s.lent := by
  have a1 := count_over (s.raw P k o) (·.worker) i { frames := F, worker := w } n.1
  have a2 := count_over (s.raw P k o) (·.lends) i { frames := F, worker := w } n.1
  have b : (s.raw P k o).count (·.worker) + s.back = s.withTask := raw_withTask (P := P) (k := k) (o := o) g e
  have w1 : ((s.raw P k o).threads i).any (·.worker) = (s.threads i).any (·.worker) := (shape_any g i).1
  have w2 : ((s.raw P k o).threads i).any (·.lends) = false := (shape_any g i).2.trans n.2.2
  have n2 := n.2.1
  rw [w1] at a1; rw [w2] at a2
  rw [on_is h]
  constructor
  · show ({ s.raw P k o with threads := _ } : State M L V).count _ + s.back = _
    have a1' : ({ s.raw P k o with threads := upd (s.raw P k o).threads i (some { frames := F, worker := w }) } : State M L V).count (·.worker) +
        ((s.threads i).any (·.worker)).toNat = (s.raw P k o).count (·.worker) + w.toNat := a1
    omega
  · unfold LSt.lent
    rw [Empty.leaving e, Empty.returning e]
    refine Eq.trans ?_ (raw_count (P := P) (k := k) (o := o) (·.lends) (·.lends) fun i x h => (g i x h).2.1)
    exact a2

theorem upd_twice {α : Type} (f : Nat → α) (i : Nat) (a b : α) : upd (upd f i a) i b = upd f i b := by
  funext j; simp only [upd]; split <;> rfl

/-- **One that's queued: official Lean's `enqueue_core` and slean's `hand` are the same,** and so is whether a worker is made for it. -/
theorem enqueue_queued (g : s.Shape P) (e : s.line = []) {i : Thr} {w se : Bool} (n : s.Aside i w se) {t : Tid} {x : Task L V} {p : Nat}
    (hx : s.tasks t = some x) {late : Bool} (hd : x.dead = false ∨ late = true) (hk : x.kind = .queued p) {F0 : List (Frame L)} (h0 : F0 ≠ []) (F : List (Frame L)) (new : Bool)
    (lk : Option Holder) (hn : new = decide (s.made - k ≤ s.withTask + se.toNat)) :
    ∃ j ≤ 1, (s.hand new t late).made = s.made + j ∧ (s.hand new t late).withTask = s.withTask ∧
      Official.enqueue (on (s.raw P k o) i F0 w lk) i F t = some (on ((s.hand new t late).raw P (k + j) none) i F w (some (.thread i))) := by
  have ⟨c1, c2⟩ := on_counts (P := P) (k := k) (o := o) g e n h0 lk
  have made : (on (s.raw P k o) i F0 w lk).made = s.made := by simp [on, raw]
  have idle : (on (s.raw P k o) i F0 w lk).idle = s.made - k - (s.withTask + se.toNat) := by
    unfold State.idle; rw [c1, made]; rfl
  have hq : decide ((on (s.raw P k o) i F0 w lk).idle = 0) = new := by
    rw [idle, hn]; congr 1; apply propext; omega
  have tasks : (on (s.raw P k o) i F0 w lk).tasks t = some x := hx
  have m : (on (s.raw P k o) i F0 w lk).max = s.max := rfl
  have wk := on_worker (a := s.raw P k o) (i := i) h0 w lk
  rw [hand_live hx hd hk]
  simp only [Official.enqueue, tasks, Option.bind_eq_bind, Option.bind_some, hk, Kind.isQueued, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, c2, made, hq, m]
  have same : ∀ (b : Bool), (if b then ((on (s.raw P k o) i F0 w lk).push p t).spawns else (on (s.raw P k o) i F0 w lk).push p t) =
        ({ on (s.raw P k o) i F0 w lk with
            queue := upd s.queue p (s.queue p ++ [t])
            made := s.made + (if b && !s.shut then 1 else 0)
            starting := k + (if b && !s.shut then 1 else 0) } : State M L V) := fun b => by
    cases b <;> cases hs : s.shut <;> simp [State.push, State.spawns, on, raw, hs]
  unfold one
  have goes : ∀ (j : Nat), some (((({ on (s.raw P k o) i F0 w lk with
        queue := upd s.queue p (s.queue p ++ [t])
        made := s.made + j
        starting := k + j } : State M L V).holds i).goes i F)) =
      some (on (({ ({ s with made := s.made + j } : LSt M L V) with queue := upd s.queue p (s.queue p ++ [t]) } : LSt M L V).raw P (k + j) none) i F w
        (some (.thread i))) := fun j => by
    simp only [State.holds, State.goes, wk]
    simp only [on, raw, upd_twice]
    rfl
  by_cases hm : (new && !s.shut && decide (s.made < s.max + s.lent)) = true
  · refine ⟨1, Nat.le_refl _, by simp [hm], by simp [hm]; rfl, ?_⟩
    simp only [Bool.and_eq_true] at hm
    have hb : (new && decide (s.made < s.max + s.lent)) = true := by simp [hm.1.1, hm.2]
    have := same true
    simp only [↓reduceIte, Bool.true_and, hm.1.2] at this
    simp only [↓reduceIte, this, hm.1.1, hm.1.2, hm.2, Bool.and_self]
    exact goes 1
  · refine ⟨0, Nat.zero_le _, by simp [hm], by simp [hm]; rfl, ?_⟩
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    have := same (new && decide (s.made < s.max + s.lent))
    have hz : ((new && decide (s.made < s.max + s.lent)) && !s.shut) = false := by
      cases new <;> cases hs : s.shut <;> simp_all
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at this
    rw [this]
    exact goes 0

theorem handing_moves (a : State M L V) (i : Thr) (t : Tid) (rest : List Tid) (below : List (Frame L)) (w : Bool) {lk : Option Holder}
    (hl : Mine a i w lk) : Official.moves P (handing a i (t :: rest) below w lk) (.thread i) = Official.handsOne (handing a i (t :: rest) below w lk) i (.hands rest :: below) t := by
  rcases hl with rfl | ⟨rfl, _⟩ <;> simp [Official.moves, Official.step, on, upd, State.mine]

/-- One that's dead is dropped by both. -/
theorem handsOne_dead {i : Thr} {t : Tid} {x : Task L V} (hx : s.tasks t = some x) (hd : x.dead = true) {F0 : List (Frame L)} (h0 : F0 ≠ [])
    (F : List (Frame L)) (w new : Bool) (lk : Option Holder) : s.hand new t = s ∧
      Official.handsOne (on (s.raw P k o) i F0 w lk) i F t = some (on (s.raw P k none) i F w (some (.thread i))) := by
  refine ⟨by unfold hand; simp [hx, hd], ?_⟩
  have tasks : (on (s.raw P k o) i F0 w lk).tasks t = some x := hx
  have wk := on_worker (a := s.raw P k o) (i := i) h0 w lk
  unfold Official.handsOne
  rw [tasks]
  simp only [Option.any_some, hd, ↓reduceIte, State.holds, State.goes, wk]
  simp only [on, upd_twice]
  rfl

/-- One that's alive is `enqueue_core`'s. -/
theorem handsOne_live {a : State M L V} {i : Thr} {t : Tid} {F0 F : List (Frame L)} {w : Bool} {lk : Option Holder} (hd : (a.tasks t).any (·.dead) = false) :
    Official.handsOne (on a i F0 w lk) i F t = Official.enqueue (on a i F0 w lk) i F t := by
  unfold Official.handsOne
  rw [show (on a i F0 w lk).tasks t = a.tasks t from rfl, hd]
  simp

theorem upd_comm {α : Type} (f : Nat → α) {i j : Nat} (n : i ≠ j) (a b : α) : upd (upd f i a) j b = upd (upd f j b) i a := by
  funext k; simp only [upd]; split <;> split <;> simp_all

theorem on_begins {i : Thr} {t : Tid} {F : List (Frame L)} {w : Bool} {lk : Option Holder} :
    (on (s.raw P k o) i F w lk).begins t = (s.begins t).map fun (s, l) => (on (s.raw P k o) i F w lk, l) := by
  have h := raw_begins (P := P) (k := k) (o := o) (s := s) (t := t)
  unfold State.begins at h ⊢
  rw [show (on (s.raw P k o) i F w lk).tasks = (s.raw P k o).tasks from rfl]
  cases hx : (s.raw P k o).tasks t with
  | none => rw [hx] at h; cases hb : s.begins t with
    | none => rfl
    | some b => rw [hb] at h; simp at h
  | some x => cases hc : x.code with
    | none =>
      rw [hx] at h
      simp only [Option.bind_eq_bind, Option.bind_some, hc, Option.bind_none] at h ⊢
      cases hb : s.begins t with
      | none => rfl
      | some b => rw [hb] at h; simp at h
    | some c' =>
      rw [hx] at h
      simp only [Option.bind_eq_bind, Option.bind_some, hc] at h ⊢
      cases hb : s.begins t with
      | none => rw [hb] at h; simp at h
      | some b =>
        rw [hb] at h
        simp only [Option.map_some] at h ⊢
        have h1 := congrArg Prod.fst (Option.some.inj h)
        have h2 := congrArg Prod.snd (Option.some.inj h)
        have h3 := congrArg (fun a => on a i F w lk) h1
        exact congrArg some (Prod.ext h3 h2)

/-- One with a thread of its own has it at once, in both, and begins some time later. -/
theorem enqueue_dedicated {i : Thr} {t : Tid} {x : Task L V} (hx : s.tasks t = some x) (hd : x.dead = false) (hk : x.kind = .dedicated)
    (hc : x.code.isSome) (n : t + 1 ≠ i) {F0 : List (Frame L)} (h0 : F0 ≠ []) (F : List (Frame L)) (w new : Bool) (lk : Option Holder) {late : Bool} :
    s.hand new t late = s.ownThread t ∧
      Official.enqueue (on (s.raw P k o) i F0 w lk) i F t = some (on ((s.hand new t late).raw P k none) i F w (some (.thread i))) := by
  have hh : s.hand new t late = s.ownThread t := by unfold hand; simp [hx, hd, hk, hc]
  refine ⟨hh, ?_⟩
  have tasks : (on (s.raw P k o) i F0 w lk).tasks t = some x := hx
  rw [hh, raw_ownThread]
  simp only [Official.enqueue, tasks, Option.bind_eq_bind, Option.bind_some, hd, hk]
  have wk := fun a : State M L V => on_worker (a := a) (i := i) h0 w lk
  simp only [State.holds, State.goes, State.ownThread, wk]
  simp only [on, upd_twice]
  congr 2
  rw [upd_comm _ (Ne.symm n)]
  rfl

/-- What can be handed on: all of it is there, has no thread yet, and has its code if it's alive. -/
def Free (s : LSt M L V) (i : Thr) (ts : List Tid) : Prop := ts.Nodup ∧ ∀ t ∈ ts, t + 1 ≠ i ∧ t < s.nextTask ∧
  ∃ x, s.tasks t = some x ∧ (x.dead = false → x.code.isSome) ∧ s.threads (t + 1) = none

theorem Keeps.isSync {s s' : LSt M L V} (h : Keeps s s') (t : Tid) : s'.isSync t = s.isSync t := by
  have := congrArg (Option.any fun x => !x.dead && x.kind == .sync) (h t)
  unfold LSt.isSync
  cases h1 : s'.tasks t <;> cases h2 : s.tasks t <;> simp_all [bare]

theorem withTask_same {s s' : LSt M L V} (h : ∀ j, (s'.threads j).any (·.worker) = (s.threads j).any (·.worker)) (h2 : s'.back = s.back)
    (h3 : s'.line = s.line) (h4 : s'.nextTask = s.nextTask) : s'.withTask = s.withTask := by
  unfold withTask count coming; rw [h2, h3, h4]; simp only [h]

/-- **The loop of `resolve_core`, up to a `sync` one:** official Lean goes from the first of these to the end of them, and is where slean is. -/
theorem hands_followed (hs : List Tid) (i : Thr) (below : List (Frame L)) (w se new : Bool) : ∀ (ts : List Tid) (s : LSt M L V) (k : Nat)
    (o lk : Option Holder), Mine (s.raw P k o) i w lk → s.Shape P → s.line = [] → s.Aside i w se → ∀ us, s.Free i (ts ++ us) → (∀ t ∈ ts, s.isSync t = false) → k ≤ s.made →
    new = decide (s.made - k ≤ s.withTask + se.toNat) →
    ∃ k' o' lk', let s' := ts.foldl (fun s t => s.hand new t) s
      Mine (s'.raw P k' o') i w lk' ∧ Follows P (handing (s.raw P k o) i (ts ++ hs) below w lk) (handing (s'.raw P k' o') i hs below w lk') ∧
      s'.Shape P ∧ s'.line = [] ∧ s'.Aside i w se ∧ s'.Free i us ∧ k' ≤ s'.made ∧ s'.made - k' = s.made - k ∧ s'.withTask = s.withTask := by
  intro ts
  induction ts with
  | nil => exact fun s k o lk hl g e n us fr _ hk _ => ⟨k, o, lk, hl, .refl, g, e, n, fr, hk, rfl, rfl⟩
  | cons t ts ih =>
    intro s k o lk hm g e n us fr ns hk hn
    obtain ⟨nd, all⟩ := fr
    obtain ⟨n1, n2, x, hx, live, no⟩ := all t (List.mem_cons_self ..)
    have ⟨nt, nd'⟩ := List.nodup_cons.mp nd
    have sy : ∀ t' ∈ ts, (s.hand new t).isSync t' = false := fun t' ht => ((hand_keeps s new t).isSync t').trans (ns t' (List.mem_cons_of_mem _ ht))
    simp only [List.foldl_cons, List.cons_append]
    -- what's needed of the state behind one
    have go : ∀ (k1 : Nat) (o1 : Option Holder), Official.moves P (handing (s.raw P k o) i (t :: (ts ++ hs)) below w lk) (.thread i) =
        some (handing ((s.hand new t).raw P k1 o1) i (ts ++ hs) below w) → (s.hand new t).Shape P → (s.hand new t).line = [] → (s.hand new t).Aside i w se →
        (s.hand new t).Free i (ts ++ us) → k1 ≤ (s.hand new t).made → (s.hand new t).made - k1 = s.made - k → (s.hand new t).withTask = s.withTask →
        ∃ k' o' lk', Mine ((ts.foldl (fun s t => s.hand new t) (s.hand new t)).raw P k' o') i w lk' ∧ Follows P (handing (s.raw P k o) i (t :: (ts ++ hs)) below w lk)
          (handing ((ts.foldl (fun s t => s.hand new t) (s.hand new t)).raw P k' o') i hs below w lk') ∧
          (ts.foldl (fun s t => s.hand new t) (s.hand new t)).Shape P ∧ (ts.foldl (fun s t => s.hand new t) (s.hand new t)).line = [] ∧
          (ts.foldl (fun s t => s.hand new t) (s.hand new t)).Aside i w se ∧ (ts.foldl (fun s t => s.hand new t) (s.hand new t)).Free i us ∧
          k' ≤ (ts.foldl (fun s t => s.hand new t) (s.hand new t)).made ∧
          (ts.foldl (fun s t => s.hand new t) (s.hand new t)).made - k' = s.made - k ∧
          (ts.foldl (fun s t => s.hand new t) (s.hand new t)).withTask = s.withTask := fun k1 o1 st g1 e1 n1 fr1 hk1 m1 w1 => by
      obtain ⟨k', o', lk', hl', f, a1, a2, a3, a4, a5, a6, a7⟩ := ih (s.hand new t) k1 o1 _ (.inl rfl) g1 e1 n1 us fr1 sy hk1 (by rw [m1, w1]; exact hn)
      exact ⟨k', o', lk', hl', .step _ st (.inr (hm.quiet (by simp))) f (hand_mem s new t) (on_calm n.1 fun u hu => by
        cases hu; right; show (s.threads (t + 1)).bind _ = none; rw [no]; rfl), a1, a2, a3, a4, a5, a6.trans m1, a7.trans w1⟩
    cases hd : x.dead with
    | true =>
      have ⟨h1, h2⟩ := handsOne_dead (P := P) (k := k) (o := o) (i := i) hx hd (F0 := .hands (t :: (ts ++ hs)) :: below) (by simp) (.hands (ts ++ hs) :: below) w new lk
      refine go k none ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [h1] <;> try assumption
      · rw [handing_moves (hl := hm)]; exact h2
      · exact ⟨nd', fun t' ht => all t' (List.mem_cons_of_mem _ ht)⟩
    | false =>
      have code := live hd
      cases kd : x.kind with
      | sync => have := ns t (List.mem_cons_self ..); simp [LSt.isSync, hx, hd, kd] at this
      | queued p =>
        obtain ⟨j, j1, m, wt, st⟩ := enqueue_queued (P := P) (k := k) (o := o) g e n hx (.inl hd) kd (late := false) (F0 := .hands (t :: (ts ++ hs)) :: below) (by simp) (.hands (ts ++ hs) :: below) new lk hn
        have hl := hand_live (new := new) (late := false) hx (.inl hd) kd
        have th : (s.hand new t).threads = s.threads := by rw [hl]; unfold one; split <;> rfl
        have nt' : (s.hand new t).nextTask = s.nextTask := by rw [hl]; unfold one; split <;> rfl
        have tk : (s.hand new t).tasks = s.tasks := by rw [hl]; exact one_tasks s new _
        refine go (k + j) none ((handing_moves _ _ _ _ _ _ hm).trans ((handsOne_live (by show (s.tasks t).any _ = _; simp [hx, hd])).trans st)) (g.of (.of_tasks tk) th) ((hand_line s new t).trans e) ?_ ?_ ?_ ?_ wt
        · exact ⟨by rw [nt']; exact n.1, by rw [th]; exact n.2⟩
        · refine ⟨nd', fun t' ht => ?_⟩
          rw [tk, th, nt']; exact all t' (List.mem_cons_of_mem _ ht)
        · omega
        · omega
      | dedicated =>
        obtain ⟨hh, st⟩ := enqueue_dedicated (P := P) (k := k) (o := o) (i := i) hx hd kd code n1 (F0 := .hands (t :: (ts ++ hs)) :: below) (by simp) (.hands (ts ++ hs) :: below) w new lk (late := false)
        have wt : (s.hand new t).withTask = s.withTask := by
          rw [hh]
          refine withTask_same (fun j => ?_) rfl rfl rfl
          simp only [LSt.ownThread, upd]
          split
          · next e' => subst e'; rw [no]; rfl
          · rfl
        have md : (s.hand new t).made = s.made := by rw [hh]; rfl
        have tk : ∀ t', t' ≠ t → (s.hand new t).tasks t' = s.tasks t' := fun t' ne => by rw [hh]; rfl
        have th : ∀ j, j ≠ t + 1 → (s.hand new t).threads j = s.threads j := fun j ne => by
          rw [hh]; simp [LSt.ownThread, upd, ne]
        refine go k none ((handing_moves _ _ _ _ _ _ hm).trans ((handsOne_live (by show (s.tasks t).any _ = _; simp [hx, hd])).trans st)) ?_ ((hand_line s new t).trans e) ?_ ?_ (by omega) (by omega) wt
        · rw [hh]; exact g.ownThread t
        · refine ⟨?_, ?_⟩
          · rw [hh]; exact n.1
          · rw [th i (Ne.symm n1)]; exact n.2
        · refine ⟨nd', fun t' ht => ?_⟩
          have ne : t' ≠ t := fun e' => nt (e' ▸ ht)
          obtain ⟨a1, a2, y, a3, a4, a5⟩ := all t' (List.mem_cons_of_mem _ ht)
          refine ⟨a1, ?_, y, ?_, a4, ?_⟩
          · rw [hh]; exact a2
          · rw [tk t' ne]; exact a3
          · rw [th (t' + 1) (fun e' => ne (Nat.succ.inj e'))]; exact a5

end Tasks.LSt

#print axioms Tasks.LSt.enqueue_queued
#print axioms Tasks.LSt.enqueue_dedicated
#print axioms Tasks.LSt.hands_followed
