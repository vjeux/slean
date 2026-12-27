import TasksAsLeans.Back

/-!
# A `bind` whose inner task has ended by the time that it would wait: its rest is handed in

Official Lean's `add_dep` calls `enqueue_core` and gives the lock back; a worker whose thread that was comes for it again. slean hands the rest in, in one step.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L} {l : L} {w : Bool}
  {fs : List (LFr L)} {t t1 : Tid} {x y : Task L V}

/-- The thread is over with `t`, which is in the limbo now. -/
theorem GoodAt.leaves (g : s.GoodAt P [] loc) (hi : s.threads i = some h0) (hw : h0.waits = none) (hf : h0.frames = .adds t t1 :: fs) (hv : s.has t1 = true) :
    (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).GoodAt P [t] (upd loc t (some .limbo)) := by
  have top := g.onTop hi hw hf (.inr rfl)
  have ok := g.thread i _ hi
  obtain ⟨x, hx, xv, xp, _⟩ := g.task t _ top.place
  have xc : x.dead = true ∨ ∃ c, x.code = some (some t1, c) := by
    have bg := ok.begun; rw [hf] at bg
    obtain ⟨⟨z, hz, q⟩, _⟩ := bg; rw [hx] at hz; cases hz; exact q
  have pm := placed_move (a := s.at_ []) (a' := (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).at_ [t]) g.mem g.nodup (t := t) (src := .runs i) (to := .limbo) (by simp)
    ⟨[], running fs, by simp [at_, hi, hf, running], by rw [then_at]; simp only [↓reduceIte, List.nil_append]; exact restOf_elim fs _ running rfl⟩
    ⟨[], [], by simp [at_], by rw [then_at]; rfl⟩ fun pl m1 m2 => by
      rw [then_at]
      cases pl with
      | limbo => exact absurd rfl m2
      | left j => dsimp only; split
                  · next e => subst e; simp only [at_, hi, Option.elim_some, hf]; exact restOf_elim fs _ leftOver rfl
                  · rfl
      | runs j => dsimp only; split
                  · next e => exact absurd (e ▸ rfl) m1
                  · rfl
      | _ => rfl
  have o1 : (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).threads (t + 1) = none := by
    rcases top.mine with ⟨sy, _⟩ | ⟨rfl, e⟩
    · cases hq : s.threads (t + 1) with
      | none =>
        by_cases e : t + 1 = i
        · rw [e, hi] at hq; cases hq
        · rw [then_other e]; exact hq
      | some z => have := (g.thread _ _ hq).plain (by simp); simp only [Nat.add_sub_cancel] at this; rw [sy] at this; cases this
    · rw [← e, then_own]; rfl
  refine g.then_ hi (· = t) none pm (same_later _) (fun _ e => by cases e) (fun d n => ⟨by simp [upd, n], rfl, fun z hz => ⟨z, rfl, rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩) (fun d e => ?_)
    (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun z hz => ok.rest top.stack top.calm top.begun z hz) (then_made g hi (by unfold restOf; split <;> simp))
  subst e
  have a1 : x.val.isSome = true → x.deps = [] ∧ x.code = none := fun e => by rw [xv] at e; cases e
  have a2 : x.promise = true → x.code = none := fun e => by rw [xp] at e; cases e
  have a3 : upd loc d (some .limbo) d = none → x.code = none := fun e => by simp [upd] at e
  refine ⟨(g.there d).mp (by simp [hx]), x, hx, ⟨a1, a2, g.dead d x hx, a3, fun pl e => ?_, fun _ _ _ => o1⟩⟩
  simp only [upd, ↓reduceIte, Option.some.injEq] at e; subst e
  refine ⟨xv, xp, ?_⟩
  rcases xc with q | ⟨c, q⟩
  · exact .inl q
  · exact .inr ⟨some t1, c, q, fun u e => by cases e; exact hv⟩

/-- slean's next state: the rest stands in the line. -/
theorem adds_step (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .adds t t1 :: fs) (hy : s.tasks t1 = some y) (hv : y.val.isSome = true)
    (sy : s.isSync t = false) : Line.step P s i =
      some (s.tr (fun _ y => y) (at1 i (restOf fs h0.worker)) id [{ free := [t], settle := fs.isEmpty && h0.worker, late := true }] 0 0) := by
  unfold Line.step
  simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hy, show y.val.isNone = false by cases h : y.val <;> simp_all, sy]
  have q := goesAs_then s hi (fun _ y => y) fs (h0.worker && !(fs.isEmpty && h0.worker)) [{ free := [t], settle := fs.isEmpty && h0.worker, late := true }]
  rw [(worker_split fs h0.worker).2] at q
  exact congrArg some q

/-- **What official Lean does with it,** from the state `S` with nothing in the line, and where it gets. -/
theorem adds_followed (g : S.GoodAt P [] loc) (line : S.line = []) (st : S.Settled) (hi : S.threads i = some h0) (hw : h0.waits = none) (hf : h0.frames = .adds t t1 :: fs)
    (hv : S.has t1 = true) (sy : S.isSync t = false) :
    By P (.thread i) (S.raw P) (((S.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).works1 { free := [t], settle := fs.isEmpty && h0.worker, late := true }).raw P) := by
  have top := g.onTop hi hw hf (.inr rfl)
  obtain ⟨n1, n2, n3⟩ := top.waits
  have gQ := g.leaves hi hw hf hv
  obtain ⟨x, hx, _, _, _⟩ := g.task t _ top.place
  have il : i ≤ S.nextTask := Nat.le_of_not_lt fun q => by have := g.threads i q; rw [hi] at this; cases this
  have ⟨w1, _⟩ := worker_split fs h0.worker
  -- the state in which the thread has gone on, and official Lean's before the step
  generalize hQ : S.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0 = Q at gQ ⊢
  generalize hse : (fs.isEmpty && h0.worker) = se at w1 ⊢
  have ti : Q.threads i = restOf fs h0.worker := by rw [← hQ, then_own]
  have ln : Q.line = [] := by rw [← hQ]; exact then_line.trans line
  have tx : Q.tasks t = some x := by rw [← hQ]; exact hx
  have aside : Q.Aside i h0.worker se := by
    refine ⟨by rw [← hQ]; exact il, ?_, ?_⟩
    · rw [ti]; unfold restOf; split
      · next h => rw [h] at w1; simpa using w1.symm
      · next h => simp only [h, Bool.false_eq_true, ↓reduceIte] at w1; simp only [Option.any_some]; omega
    · rw [ti]; unfold restOf; split <;> rfl
  have same : ∀ j y, j ≠ i → S.threads j = some y → (S.then_ (fun _ y => y) i none 0 0).thread P y = S.thread P y := fun j y _ hj =>
    g.sameThread (same_later _) (fun u y hy _ => congrArg (fun o => Option.bind o (·.val)) hy) hj
  have at_ := frame_raw (P := P) hi hw hf (F := .adds t t1) rfl
  have onS : ∀ (F : List (Frame L)) (lk : Option Holder), on (Q.raw P 0 none) i F h0.worker lk = put1 (S.raw P) lk S.tasks i F h0.worker := fun F lk => by
    rw [← hQ, on_then _ _ none, raw_on _ _ _ same]
  have e0 : on (Q.raw P 0 none) i (.adds t t1 :: fs.filterMap LFr.abs) h0.worker none = S.raw P := by
    rw [onS]; unfold put1
    have : upd (S.raw P).threads i (some { frames := .adds t t1 :: fs.filterMap LFr.abs, worker := h0.worker }) = (S.raw P).threads := by
      funext j; simp only [upd]; split
      · next e => rw [e, at_]
      · rfl
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, this]; rfl
  have hn := none_is (s := Q) se
  have ns : Q.isSync t = false := by have : Q.isSync t = S.isSync t := by rw [← hQ]; rfl
                                     rw [this]; exact sy
  obtain ⟨loc2, g2, wt, _⟩ := gQ.hand (Q.none_ se) ns (late := true)
  -- where the thread `i` is as before, `on` changes nothing but the lock
  have fold : ∀ (W : LSt M L V) (j : Nat) (lk : Option Holder), W.threads i = Q.threads i → on (W.raw P j none) i (fs.filterMap LFr.abs) h0.worker lk = { W.raw P j none with lock := lk } := fun W j lk h => by
    have em := abs_isEmpty top.stack
    have ow : (W.raw P j none).threads i = if (fs.filterMap LFr.abs).isEmpty then none else some { frames := fs.filterMap LFr.abs, worker := h0.worker } := by
      show (W.threads i).bind _ = _
      rw [h, ti, em]; unfold restOf
      cases hq : fs.isEmpty with
      | true => rfl
      | false => rw [hq] at em; simp [LSt.thread, em]
    unfold on
    have : upd (W.raw P j none).threads i (if (fs.filterMap LFr.abs).isEmpty then none else some { frames := fs.filterMap LFr.abs, worker := h0.worker }) = (W.raw P j none).threads := by
      funext d; simp only [upd]; split
      · next e => rw [e, ow]
      · rfl
    rw [this]
  -- a dead one that isn't for the queue is dropped by both
  have gone : x.dead = true → x.kind.isQueued = false → ∃ j, (Q.hand (Q.none_ se) t true).made = Q.made + j ∧
      Official.enqueue (on (Q.raw P 0 none) i (.adds t t1 :: fs.filterMap LFr.abs) h0.worker none) i (fs.filterMap LFr.abs) t =
        some { (Q.hand (Q.none_ se) t true).raw P j none with lock := some (.thread i) } := fun hd hq => by
    have hh : Q.hand (Q.none_ se) t true = Q := by unfold LSt.hand; simp [tx, hd, hq]
    have tk : (on (Q.raw P 0 none) i (.adds t t1 :: fs.filterMap LFr.abs) h0.worker none).tasks t = some x := tx
    refine ⟨0, by rw [hh]; rfl, ?_⟩
    rw [hh, ← fold Q 0 _ rfl]
    unfold Official.enqueue
    simp only [tk, Option.bind_eq_bind, Option.bind_some, hd, hq, Bool.not_false, Bool.and_self, ↓reduceIte, State.holds, State.goes, on_worker (a := Q.raw P 0 none) (i := i) (F := .adds t t1 :: fs.filterMap LFr.abs) (by simp) h0.worker none]
    simp only [on, upd_twice]
    rfl
  have code : x.dead = false → x.code.isSome = true := fun hd => by
    obtain ⟨y, hy, _, _, hc⟩ := gQ.task t _ ((gQ.mem .limbo t).mp (List.mem_cons_self ..))
    rw [tx] at hy; cases hy; exact CanBegin.code hc hd
  -- `enqueue_core`
  obtain ⟨j, md, step⟩ : ∃ j, (Q.hand (Q.none_ se) t true).made = Q.made + j ∧ Official.enqueue (on (Q.raw P 0 none) i (.adds t t1 :: fs.filterMap LFr.abs) h0.worker none) i (fs.filterMap LFr.abs) t =
      some { (Q.hand (Q.none_ se) t true).raw P j none with lock := some (.thread i) } := by
    cases hd : x.kind with
    | sync =>
      have hd1 : x.dead = true := by
        unfold isSync at ns; rw [tx] at ns
        cases h : x.dead with
        | true => rfl
        | false => simp [h, hd] at ns
      exact gone hd1 (by rw [hd]; rfl)
    | queued p =>
      obtain ⟨j, _, md, _, st⟩ := enqueue_queued (P := P) (k := 0) (o := none) gQ.toShape ln aside tx (.inr rfl) hd (late := true) (F0 := .adds t t1 :: fs.filterMap LFr.abs) (by simp)
        (fs.filterMap LFr.abs) (Q.none_ se) none hn
      have th : (Q.hand (Q.none_ se) t true).threads i = Q.threads i := by rw [hand_live (late := true) tx (.inr rfl) hd]; unfold one; split <;> rfl
      exact ⟨j, md, by rw [Nat.zero_add, fold _ _ _ th] at st; exact st⟩
    | dedicated =>
      cases hd1 : x.dead with
      | true => exact gone hd1 (by rw [hd]; rfl)
      | false =>
        -- the thread was its own: it gets a new one, with the same number
        obtain ⟨rfl, e⟩ : fs = [] ∧ i = t + 1 := top.mine.resolve_left fun h => by have := h.1; simp [hx, hd] at this
        subst e
        have hc := code hd1
        have hh : Q.hand (Q.none_ se) t true = Q.ownThread t := by unfold LSt.hand; simp [tx, hd1, hd, hc]
        refine ⟨0, by rw [hh]; rfl, ?_⟩
        have tk : (on (Q.raw P 0 none) (t + 1) [.adds t t1] h0.worker none).tasks t = some x := tx
        rw [hh, raw_ownThread]
        unfold Official.enqueue
        simp only [List.filterMap_nil, tk, Option.bind_eq_bind, Option.bind_some, hd1, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [on, State.holds, State.goes, State.ownThread, List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, upd_twice, Option.pure_def]
  -- the step whole: the lock is given back, and a worker whose thread is over comes back
  have em := abs_isEmpty top.stack
  obtain ⟨y1, hy1, hv1⟩ : ∃ y1, S.tasks t1 = some y1 ∧ y1.val.isNone = false := by
    unfold LSt.has at hv
    cases h : S.tasks t1 with
    | none => rw [h] at hv; cases hv
    | some y => rw [h] at hv; exact ⟨y, rfl, by cases h2 : y.val <;> simp_all⟩
  have mv : Official.moves P (S.raw P) (.thread i) = some { (Q.hand (Q.none_ se) t true).raw P j none with back := if se then (Q.hand (Q.none_ se) t true).back + 1 else (Q.hand (Q.none_ se) t true).back } := by
    rw [e0] at step
    have tq : (S.raw P).tasks = S.tasks := rfl
    have l0 : (S.raw P).lock = none := rfl
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, tq, hy1, hv1, step, em, hse, Official.unlock]
    rfl
  have ln2 : (Q.hand (Q.none_ se) t true).line = [] := (hand_line _ _ _).trans ln
  have q0 := st.quiet (P := P) g.toShape line
  have mQ : Q.withTask + se.toNat ≤ Q.made := by rw [← hQ, ← hse]; exact all_made g hi fs
  rw [works1_any]
  have e1 : ({ free := [t], settle := se, late := true } : Entry).free.foldl (fun a t => a.hand (Q.none_ se) t true) (Q.spare (Q.none_ se) { free := [t], settle := se, late := true }) = Q.hand (Q.none_ se) t true := by
    simp only [List.foldl_cons, List.foldl_nil, spare, Bool.false_eq_true, ↓reduceIte]
  show By P (.thread i) (S.raw P) ((starts.go (({ free := [t], settle := se, late := true } : Entry).free.foldl (fun a t => a.hand (Q.none_ se) t true) (Q.spare (Q.none_ se) { free := [t], settle := se, late := true })).queued
    (({ free := [t], settle := se, late := true } : Entry).free.foldl (fun a t => a.hand (Q.none_ se) t true) (Q.spare (Q.none_ se) { free := [t], settle := se, late := true }))).raw P)
  rw [e1]
  refine By.trans (.one mv (.inr q0) (g.calm i (by rw [hi]; rfl))) ?_
  cases se with
  | false => exact (drain _ _ (Nat.le_refl _) g2.toShape g2.toQueue ln2 j).1 (by simp only [Bool.toNat_false] at mQ; omega)
  | true => exact (drain_back _ _ (Nat.le_refl _) g2.toShape g2.toQueue ln2 j).1 (by simp only [Bool.toNat_true] at mQ; omega)

/-- **A late `bind`** that isn't `sync`, dead or alive. -/
theorem adds_late (g : s.Inv P) (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .adds t t1 :: fs)
    (hv : s.has t1 = true) (sy : s.isSync t = false) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have st := g.locked
  have top := gg.onTop hi hw hf (.inr rfl)
  obtain ⟨n1, n2, n3⟩ := top.waits
  obtain ⟨y, hy, hyv⟩ : ∃ y, s.tasks t1 = some y ∧ y.val.isSome = true := by
    unfold LSt.has at hv
    cases h : s.tasks t1 with
    | none => rw [h] at hv; cases hv
    | some y => rw [h] at hv; exact ⟨y, rfl, by simpa using hv⟩
  have hid : s.Hides (fun _ y => y) i (restOf fs h0.worker) [{ free := [t], settle := fs.isEmpty && h0.worker, late := true }] 0 0 := by
    refine ⟨⟨h0, hi, ?_, ?_, ?_⟩, fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩
    · rw [n1]; cases fs <;> cases h0.worker <;> rfl
    · cases fs <;> cases h0.worker <;> rfl
    · rw [n1]; cases fs <;> cases h0.worker <;> rfl
  refine ⟨_, adds_step hi hr hw hf hy hyv sy, ?_, ?_⟩
  · -- official Lean
    obtain ⟨loc2, g2⟩ := gg.go s.line rfl
    have g2 : s.locked.GoodAt P [] loc2 := g2
    have kp := locked_keeps s
    have hi2 := locked_thread gg hi
    have fo := adds_followed g2 (locked_line s) st hi2 hw hf (by rw [has_iff, kp.val, ← has_iff]; exact hv) ((kp.isSync t).trans sy)
    rw [abs_raw, abs_raw, hid.locked gg]
    have ln : ({ s.locked.tr (fun _ y => y) (at1 i (restOf fs h0.worker)) id [{ free := [t], settle := fs.isEmpty && h0.worker, late := true }] 0 0 with line := [] } : LSt M L V) =
        s.locked.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0 := by
      simp only [tr, locked_line, List.append_nil]
    simp only [locked.go]
    rw [ln]
    exact fo
  · -- the invariant
    obtain ⟨loc3, g3⟩ := (gg.leaves hi hw hf hv).handsIn1 (fs.isEmpty && h0.worker) [{ free := [t], settle := fs.isEmpty && h0.worker, late := true }] rfl (by cases (fs.isEmpty && h0.worker) <;> rfl)
      (fun u hu => by cases List.mem_singleton.mp hu; exact sy) (all_made gg hi fs)
    rw [← tr_then] at g3
    exact ⟨⟨⟨loc3, g3⟩, fun hl => by have := (List.append_eq_nil_iff.mp (show s.line ++ [_] = [] from hl)).2; cases this⟩, fun j n => .inl (hid.past gg n)⟩

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.leaves
#print axioms Tasks.LSt.adds_step
#print axioms Tasks.LSt.adds_followed
#print axioms Tasks.LSt.adds_late
