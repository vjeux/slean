import TasksAsLeans.OnAll

/-!
# What's left is handed on, both sides: up to a `sync` one

The lists are divided anew: what stands before the `sync` one goes, it begins, and what's behind it stays with the thread.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {h0 : LTh L}
  {φ : Tid → Option (Task L V) → Option (Task L V)} {fs : List (LFr L)}

theorem hands_facts (rest : List (List Tid)) (below : List (LFr L)) : running (rest.map LFr.hands ++ below) = running below ∧ leftOver (rest.map LFr.hands ++ below) = rest.flatten ++ leftOver below ∧
    (rest.map LFr.hands ++ below).filterMap LFr.abs = rest.map Frame.hands ++ below.filterMap LFr.abs := by
  induction rest with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons l rest ih =>
    refine ⟨ih.1, ?_, ?_⟩
    · show l ++ leftOver (rest.map LFr.hands ++ below) = _
      rw [ih.2.1, List.flatten_cons, List.append_assoc]
    · show Frame.hands l :: (rest.map LFr.hands ++ below).filterMap LFr.abs = _
      rw [ih.2.2]; rfl

theorem hands_stack {T : Table L V} {i : Thr} (rest : List (List Tid)) {below : List (LFr L)} (st : Stack T i below) : Stack T i (rest.map .hands ++ below) := by
  induction rest with
  | nil => exact st
  | cons l rest ih => exact ih

theorem hands_calm (rest : List (List Tid)) {below : List (LFr L)} (h : ∀ f ∈ below, f.calm = true) : ∀ f ∈ rest.map LFr.hands ++ below, f.calm = true := fun f hf => by
  rcases List.mem_append.mp hf with q | q
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp q; rfl
  · exact h f q

/-- **The state in which the lists are divided anew,** and the one in which the `sync` one has begun. -/
theorem Start.divided (st : S.Start P φ i h0 fs) {ls0 : List (List Tid)} {l1 q : List Tid} {t : Tid} {ls' : List (List Tid)}
    (e : (Line.left fs).1 = ls0 ++ (l1 ++ t :: q) :: ls') (sy : ((φ t (S.tasks t)).any fun x => !x.dead && x.kind == .sync) = true) :
    (∃ loc, (S.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0).GoodAt P (t :: (ls0.flatten ++ l1)) loc) ∧
      (∀ l, ∃ loc, (begunOn (S.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0) i t l ((q :: ls').map .hands ++ (Line.left fs).2) h0.worker).GoodAt P (ls0.flatten ++ l1) loc) ∧
      ∃ x f c, φ t (S.tasks t) = some x ∧ x.dead = false ∧ x.kind = .sync ∧ x.code = some (f, c) := by
  obtain ⟨hg1, hg2, _⟩ := hands_facts (L := L) (q :: ls') (Line.left fs).2
  have sg := hands_stack (q :: ls') st.stack
  have cg := hands_calm (q :: ls') st.calm
  obtain ⟨loc, g⟩ := st.divide (lim' := t :: (ls0.flatten ++ l1)) (gs := (q :: ls').map .hands ++ (Line.left fs).2) (by
    rw [hg2, e]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc, List.cons_append]
    exact (List.Perm.trans (by rw [← List.append_assoc]) List.perm_middle).trans (by rw [List.append_assoc])) hg1 sg cg
  have g : (S.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0).GoodAt P (t :: (ls0.flatten ++ l1)) loc := g
  have lt : loc t = some .limbo := (g.mem .limbo t).mp (List.mem_cons_self ..)
  obtain ⟨x, hx, _, _, hc⟩ := g.task t _ lt
  have hx' : φ t (S.tasks t) = some x := hx
  rw [hx'] at sy
  simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at sy
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (CanBegin.code hc sy.1)
  refine ⟨⟨loc, g⟩, fun l => ⟨_, g.beginsOn (h0 := { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) then_own rfl ?_ (by simp) rfl rfl sg cg fun u hu => st.begun u (hg1 ▸ hu)⟩, x, y.1, y.2, hx', sy.1, sy.2, hy⟩
  show (φ t (S.tasks t)).any _ = true
  rw [hx']; simp [sy.2]

/-! ## Both sides -/

/-- `φ`, and `t` begins. -/
abbrev also1 (φ : Tid → Option (Task L V) → Option (Task L V)) (t : Tid) : Tid → Option (Task L V) → Option (Task L V) := fun d y => starts1 t d (φ d y)

theorem sync_hides (f : s.Fine φ) (hi : s.threads i = some h0) (hl : h0.lends = false) {t : Tid} (nt : ¬ s.Has t) (now : List Tid) (F : List (LFr L)) :
    s.Hides (also1 φ t) i (some { frames := F, worker := h0.worker }) (endEntry now false) 0 0 := by
  have q := endEntry_settle now false
  refine ⟨⟨h0, hi, ?_, ?_, ?_⟩, fun u hu => ?_, fun u hu x => ?_, fun u x => ?_, fun u x hx hv => ?_, q.2.2⟩
  · rw [q.2.1, hl]; rfl
  · rw [q.1]; rfl
  · rw [q.1, q.2.1, hl]; rfl
  · show starts1 t u (φ u none) = none
    rw [f.no u hu]; unfold starts1; split <;> rfl
  · have n : u ≠ t := fun e => nt (e ▸ hu)
    obtain ⟨y, a1, a2, a3, a4, a5⟩ := f.yes u hu x
    exact ⟨y, by simp [also1, starts1, n, a1], a2, a3, a4, by simp [also1, starts1, n, a5]⟩
  · show (starts1 t u (φ u _)).bind _ = (starts1 t u (φ u _)).bind _
    rw [starts1_val, starts1_val]; exact f.plain u x
  · show (starts1 t u (φ u _)).bind _ = _
    rw [starts1_val]; exact f.val u x hx hv

/-- slean's step, where a `sync` one is the first that begins. -/
theorem handsOn_sync {now : List Tid} {t : Tid} {rest : List (List Tid)} (up : Line.upTo s (Line.left fs).1 = (now, some (t, rest))) (hi : s.threads i = some h0)
    {x : Task L V} {f : Option Tid} {c : Option V → L} (hx : φ t (s.tasks t) = some x) (hc : x.code = some (f, c)) :
    s.handsOn φ i fs = some (((s.tr (also1 φ t) (at1 i (some { frames := .runs (some t) (c (f.bind fun f => (φ f (s.tasks f)).bind (·.val))) :: (rest.map .hands ++ (Line.left fs).2), worker := h0.worker })) id
      (endEntry now false) 0 0).tells (Line.through1 s (Line.left fs).1)).tellsEarly true) := by
  unfold handsOn
  rw [up]
  dsimp only
  rw [begins_is (Q := ({ s with tasks := fun d => φ d (s.tasks d) } : LSt M L V)) (t := t) hx hc]
  simp only [Option.map_some, Option.some.injEq]
  have ce : cutEntry now = endEntry now false := by unfold cutEntry endEntry; cases now.isEmpty <;> rfl
  rw [ce]
  congr 2
  simp only [LSt.goes, goesAs, isWorker, hi, Option.any_some, tr, id, Nat.add_zero, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  congr 1

theorem also1_same (f : s.Fine φ) (t : Tid) (S : LSt M L V) (k : Keeps s S) (u : Tid) : (also1 φ t u (S.tasks u)).bind (·.val) = (also1 φ t u (s.tasks u)).bind (·.val) := by
  show (starts1 t u (φ u _)).bind _ = (starts1 t u (φ u _)).bind _
  rw [starts1_val, starts1_val]; exact f.same S k u

theorem starts1_sync (t u : Tid) (y : Option (Task L V)) : ((starts1 t u y).any fun x => !x.dead && x.kind == .sync) = y.any fun x => !x.dead && x.kind == .sync := by
  unfold starts1; split
  · cases y <;> rfl
  · rfl

/-- **A `sync` one is among them: all before it is handed on, and it begins.** `na`: nobody who waits for good is told by it. -/
theorem onSync (g : s.Inv P) (f : s.Fine φ) (a : s.Start P φ i h0 fs) (a' : s.locked.Start P φ i h0 fs)
    {ls0 : List (List Tid)} {l1 q : List Tid} {t : Tid} {ls' : List (List Tid)} (e : (Line.left fs).1 = ls0 ++ (l1 ++ t :: q) :: ls')
    (up : Line.upTo s (Line.left fs).1 = (ls0.flatten ++ l1, some (t, q :: ls'))) (ns : ∀ u ∈ ls0.flatten ++ l1, s.isSync u = false) (ht : s.isSync t = true)
    {lk : Option Holder} (ml : Mine ((s.locked.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0).raw P 0 none) i h0.worker lk)
    (first : Follows P (s.locked.raw P) (loops ((s.locked.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0).raw P 0 none) i (Line.left fs).1
      ((Line.left fs).2.filterMap LFr.abs) h0.worker lk)) 
    (na : ∀ j h, j ≠ i → s.threads j = some h → h.asked = true → h.waits.any (·.any fun u => ((φ u (s.tasks u)).bind (·.val)).isSome) = false) :
    ∃ s1, s.handsOn φ i fs = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have kp := locked_keeps s
  -- the task that begins is the same in both states
  obtain ⟨⟨loc3, gT⟩, gB, x, d, c, hx, x1, x2, x3⟩ := a.divided e ((f.sync s (.refl s) t).trans ht)
  obtain ⟨⟨loc4, gT'⟩, gB', _⟩ := a'.divided e ((f.sync _ kp t).trans ((kp.isSync t).trans ht))
  have nt : ¬ s.Has t := fun h => gT.limbo_notHas (List.mem_cons_self ..) (by
    rcases h with ⟨p, h⟩ | ⟨en, h, h'⟩
    · exact .inl ⟨p, h⟩
    · exact .inr ⟨en, by rw [then_line]; exact h, h'⟩)
  have tt := locked_other nt
  have hx' : φ t (s.locked.tasks t) = some x := by rw [tt]; exact hx
  have ours := handsOn_sync (i := i) up a.thread hx x3
  obtain ⟨l, hl⟩ : ∃ l, l = c (d.bind fun f => (φ f (s.tasks f)).bind (·.val)) := ⟨_, rfl⟩
  rw [← hl] at ours
  have t1 : Line.through1 s (Line.left fs).1 = !ls0.isEmpty := by rw [e]; exact through1_cut ns ht
  rw [t1] at ours
  -- slean's side
  obtain ⟨loc5, gB1⟩ := gB l
  have gD := gB1
  unfold begunOn at gD
  rw [then_then] at gD
  have ⟨iv, ab⟩ := finish_ours g (sync_hides f a.thread a.lends nt (ls0.flatten ++ l1) (.runs (some t) l :: ((q :: ls').map .hands ++ (Line.left fs).2))) ⟨_, gD⟩
    (fun u hu => (starts1_sync t u _).trans ((f.sync s (.refl s) u).trans (ns u hu))) (by rw [Bool.toNat_false, Nat.add_zero]; exact gD.made) (also1_same f t _ kp) (!ls0.isEmpty) true
  refine ⟨_, ours, ?_, iv, fun j n => .inl ((sync_hides f a.thread a.lends nt (ls0.flatten ++ l1) (.runs (some t) l :: ((q :: ls').map .hands ++ (Line.left fs).2))).past_told gg n (!ls0.isEmpty) true)⟩
  -- official Lean's
  obtain ⟨loc6, gB2⟩ := gB' l
  have F : (s.locked.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0).First P i t (ls0.flatten ++ l1) ((q :: ls').map .hands ++ (Line.left fs).2) h0.worker l loc4 := by
    refine ⟨gT', then_line.trans (locked_line s), then_own, ⟨x, d, c, hx', x1, x2, x3, ?_⟩, fun u hu => (f.sync _ kp u).trans ((kp.isSync u).trans (ns u hu))⟩
    rw [hl]
    cases d with
    | none => rfl
    | some y => exact congrArg (fun o => c o) (f.same _ kp y)
  have hh : (s.locked.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0).has = fun u => ((φ u (s.tasks u)).bind (·.val)).isSome := by
    funext u; rw [has_iff]; exact congrArg _ (f.same _ kp u)
  obtain ⟨th, _⟩ := through_sync F ((hands_facts (L := L) (q :: ls') (Line.left fs).2).2.2) ml gB2 fun _ j h hj hq => by
    rw [hh]
    by_cases ej : j = i
    · subst ej; rw [then_own] at hj; cases hj; cases hq
    · rw [then_other ej] at hj
      cases hs : s.threads j with
      | none => rw [(GoodAt.newThread s.line hs hj).1]; rfl
      | some y =>
        have := locked_thread gg hs
        rw [hj] at this; cases this
        exact na j _ ej hs hq
  rw [ab, abs_raw]
  rw [← e] at th
  refine Follows.by_ first ?_
  have e3 : after1 (s.locked.then_ φ i (some { frames := (q :: ls').map .hands ++ (Line.left fs).2, worker := h0.worker }) 0 0) i t (ls0.flatten ++ l1) ((q :: ls').map .hands ++ (Line.left fs).2) h0.worker l =
      (s.locked.then_ (also1 φ t) i (some { frames := .runs (some t) l :: ((q :: ls').map .hands ++ (Line.left fs).2), worker := h0.worker }) 0 0).works1 { free := ls0.flatten ++ l1, settle := false } := by
    unfold after1 begunOn; rw [then_then]
  rw [e3] at th
  have hk : ((s.locked.then_ (also1 φ t) i (some { frames := .runs (some t) l :: ((q :: ls').map .hands ++ (Line.left fs).2), worker := h0.worker }) 0 0).works1 { free := ls0.flatten ++ l1, settle := false }).has =
      (s.locked.then_ (also1 φ t) i (some { frames := .runs (some t) l :: ((q :: ls').map .hands ++ (Line.left fs).2), worker := h0.worker }) 0 0).has := by
    funext u; rw [has_iff, has_iff, (works1_keeps _ _).val]
  rw [hk] at th
  exact th

end Tasks.LSt

#print axioms Tasks.LSt.Start.divided
#print axioms Tasks.LSt.onSync
