import TasksAsLeans.Moves

/-!
# What stays true of the others when the table of tasks changes

`TLater T T' t`: every task is there still and is what it was, later on; only `t` may have begun. Then all that was said of a place or a thread stays so,
unless it was said of `t`.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {T T' : Table L V} {t : Option Tid}

theorem TLater.can (h : TLater T T' t) {_u : Tid} {x y : Task L V} (hy : Later x y) (c : CanBegin T x) : CanBegin T' y := by
  obtain ⟨_, _, h1 | ⟨h1, h2⟩⟩ := hy
  · exact .inl h1.1
  · rcases c with c | ⟨f, c, e, v⟩
    · exact .inl (h2 c)
    · exact .inr ⟨f, c, h1.trans e, fun u' e' => h.has (v u' e')⟩

theorem TLater.place (h : TLater T T' t) {x y : Task L V} (hy : Later x y) {pl : Place} (c : InPlace T x pl) : InPlace T' y pl := by
  have cb : CanBegin T x → CanBegin T' y := h.can (_u := 0) hy
  obtain ⟨k, _, d⟩ := hy
  have dd : x.dead = true → y.dead = true := fun e => by rcases d with ⟨d, _⟩ | ⟨_, d⟩; exact d; exact d e
  cases pl with
  | queue p => exact ⟨k.trans c.1, cb c.2⟩
  | line => exact ⟨c.1.elim (fun e => .inl (dd e)) (fun e => .inr (by rw [k]; exact e)), cb c.2⟩
  | dep u =>
    rcases c with c | ⟨g, c⟩
    · exact .inl (dd c)
    · rcases d with ⟨d, _⟩ | ⟨d, _⟩
      · exact .inl d
      · exact .inr ⟨g, d.trans c⟩
  | left _ | limbo => exact cb c
  | runs _ => trivial

theorem TLater.pool (h : TLater T T' t) {c : Option Tid} (hc : ∀ u, c = some u → (T u).isSome = true) : T'.pool c = T.pool c := by
  cases c with
  | none => rfl
  | some u =>
    unfold Table.pool
    simp only [Option.bind_some]
    rw [show ((T' u).map fun x => x.kind) = (T u).map fun x => x.kind from h.kind (hc u rfl)]

theorem TLater.stack (h : TLater T T' t) {i : Thr} : ∀ {fs : List (LFr L)}, Stack T i fs → Stack T' i fs := by
  have one : ∀ u, (T u).any (·.kind == .sync) = true → (T' u).any (·.kind == .sync) = true := fun u e => by
    cases hx : T u with
    | none => simp [hx] at e
    | some x => obtain ⟨y, hy, k, _⟩ := h u x hx; simp only [hx, Option.any_some] at e; simp only [hy, Option.any_some, k]; exact e
  intro fs
  induction fs with
  | nil => exact id
  | cons f fs ih =>
    cases f with
    | runs c l => cases c with
      | none => exact id
      | some c => exact fun g => ⟨g.1.imp (fun q => ⟨one c q.1, q.2⟩) id, ih g.2⟩
    | looked c _ _ | adds c _ => exact fun g => ⟨g.1.imp (fun q => ⟨one c q.1, q.2⟩) id, ih g.2⟩
    | hands _ => exact ih
    | starts _ => exact id

/-- For `u`, which has begun: still so. -/
theorem TLater.noCode (h : TLater T T' t) {u : Tid} (nt : some u ≠ t) (g : ∃ x, T u = some x ∧ x.code = none) : ∃ x, T' u = some x ∧ x.code = none := by
  obtain ⟨x, hx, c⟩ := g
  obtain ⟨y, hy, _, _, l⟩ := h u x hx
  obtain ⟨_, _, d | d⟩ := l nt
  · exact ⟨y, hy, d.2⟩
  · exact ⟨y, hy, d.1.trans c⟩

theorem TLater.begun (h : TLater T T' t) {fs : List (LFr L)} (nt : ∀ u ∈ running fs, some u ≠ t) (g : Begun T fs) : Begun T' fs := by
  have all : ∀ gs : List (LFr L), (∀ u ∈ running gs, some u ≠ t) → (∀ u ∈ running gs, ∃ x, T u = some x ∧ x.code = none) → ∀ u ∈ running gs, ∃ x, T' u = some x ∧ x.code = none :=
    fun gs n g u hu => h.noCode (n u hu) (g u hu)
  cases fs with
  | nil => exact all _ nt g
  | cons f fs =>
    cases f with
    | adds u t1 =>
      obtain ⟨⟨x, hx, c⟩, r⟩ := g
      refine ⟨?_, all fs (fun u' hu => nt u' (List.mem_cons_of_mem _ hu)) r⟩
      obtain ⟨y, hy, _, _, l⟩ := h u x hx
      obtain ⟨_, _, d | d⟩ := l (nt u (List.mem_cons_self ..))
      · exact ⟨y, hy, .inl d.1⟩
      · exact ⟨y, hy, c.imp d.2 fun ⟨g, e⟩ => ⟨g, d.1.trans e⟩⟩
    | starts u =>
      obtain ⟨⟨x, hx, c⟩, r⟩ := g
      refine ⟨?_, all fs (fun u' hu => nt u' (List.mem_cons_of_mem _ hu)) r⟩
      obtain ⟨y, hy, _, _, l⟩ := h u x hx
      exact ⟨y, hy, h.can (_u := 0) (l (nt u (List.mem_cons_self ..))) c⟩
    | runs _ _ | looked _ _ _ | hands _ => exact all _ nt g

theorem TLater.waits (h : TLater T T' t) {x : LTh L} (hc : ∀ c l fs, x.frames = .runs c l :: fs → ∀ u, c = some u → (T u).isSome = true) (g : WaitsOk P T x) :
    WaitsOk P T' x := by
  unfold WaitsOk at *
  cases hw : x.waits with
  | none => rw [hw] at g; exact g
  | some ts =>
    rw [hw] at g
    obtain ⟨c, l, fs, hf, ht, g⟩ := g
    have hp := h.pool (hc c l fs hf)
    refine ⟨c, l, fs, hf, fun e => ?_, ?_⟩
    · obtain ⟨u, hu, hv⟩ := List.any_eq_true.mp (ht e)
      exact List.any_eq_true.mpr ⟨u, hu, h.has hv⟩
    · rcases g with ⟨u, k, a, e, g1, g2⟩ | g
      · exact .inl ⟨u, k, a, e, by rw [hp]; exact g1, by rw [hp]; exact g2⟩
      · exact .inr g

/-- **A thread that has nothing to do with `t` is as it was.** -/
theorem TLater.thread (h : TLater T T' t) {i : Thr} {x : LTh L} (g : ThreadOk P T i x) (nt : ∀ u ∈ running x.frames, some u ≠ t)
    (run : ∀ u ∈ running x.frames, (T u).isSome = true) (its : i ≠ 0 → (T (i - 1)).isSome = true) : ThreadOk P T' i x where
  more := g.more
  stack := h.stack g.stack
  calm := g.calm
  begun := h.begun nt g.begun
  worker := by
    rw [g.worker]
    by_cases e : i = 0
    · simp [e]
    · rw [h.pool (c := some (i - 1)) fun u hu => by cases hu; exact its e]
  waits := h.waits (fun c l fs hf u hc => run u (by rw [hf, hc]; simp [running])) g.waits
  plain n := by
    have k := h.kind (its n)
    have := g.plain n
    cases hx : T (i - 1) with
    | none => have q := its n; rw [hx] at q; cases q
    | some x =>
      cases hy : T' (i - 1) with
      | none => rfl
      | some y => rw [hx] at k this; rw [hy] at k; simp only [Option.map_some, Option.some.injEq] at k; simp only [Option.any_some, k] at this ⊢; exact this

end Tasks.LSt

#print axioms Tasks.LSt.TLater.thread
#print axioms Tasks.LSt.TLater.place
