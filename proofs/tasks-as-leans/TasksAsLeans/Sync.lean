import TasksAsLeans.Through

/-!
# What's handed on up to a `sync` task, which begins: official Lean's side

Official Lean hands on what stands before it, then it begins on the thread, and the lock is free. slean lets it begin first and hands the others in; that's the
same (`begunOn_sees`), since neither the queue nor what's handed on knows of it.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {Q : LSt M L V} {loc loc2 : Tid → Option Place} {i : Thr} {now : List Tid} {t : Tid}

/-- What's handed on and what's queued. -/
def Others (Q : LSt M L V) (now : List Tid) (u : Tid) : Prop := Q.Has u ∨ u ∈ now

theorem GoodAt.others (g : Q.GoodAt P (t :: now) loc) {u : Tid} (a : Q.Others now u) : u ≠ t ∧ Q.threads (u + 1) = none ∧ u < Q.nextTask := by
  have lt : loc t = some .limbo := (g.mem .limbo t).mp (List.mem_cons_self ..)
  rcases a with h | h
  · have ht := g.has_thread h
    refine ⟨fun e => ?_, ht⟩
    rcases g.has_loc h with ⟨p, q⟩ | q <;> rw [e, lt] at q <;> cases q
  · have lu : loc u = some .limbo := (g.mem .limbo u).mp (List.mem_cons_of_mem _ h)
    obtain ⟨x, hx, _⟩ := g.task u _ lu
    exact ⟨fun e => (List.nodup_cons.mp (g.nodup .limbo)).1 (e ▸ h), g.own u _ lu (by simp), (g.there u).mp (by simp [hx])⟩

theorem begunOn_sees (g : Q.GoodAt P (t :: now) loc) {y : LTh L} (ti : Q.threads i = some y) (hl : y.lends = false) (l : L) (gs : List (LFr L)) :
    Q.Sees (starts1 t) (at1 i (some { frames := .runs (some t) l :: gs, worker := y.worker })) id [] 0 0 (Q.Others now) ∧
      Hidden (V := V) (starts1 t) (at1 i (some ({ frames := .runs (some t) l :: gs, worker := y.worker } : LTh L))) (Q.Others now) := by
  have cn := fun p => tr_counts (φ := starts1 t) (h := some ({ frames := .runs (some t) l :: gs, worker := y.worker } : LTh L)) (ext := []) (δ := 0) (β := 0) (m := id) g ti p
  have ni : ∀ u, Q.Others now u → u + 1 ≠ i := fun u a e => by have := (g.others a).2.1; rw [e, ti] at this; cases this
  refine ⟨⟨fun p u hu => .inl (.inl ⟨p, hu⟩), fun u _ x f c _ _ => starts1_val t f _, ?_, ?_, ?_, fun u a => by simp [at1, ni u a], fun u a => (g.others a).2.2⟩,
    ⟨fun u _ => by unfold starts1; split <;> rfl, fun u a x => ⟨x, by simp [starts1, (g.others a).1], rfl, rfl, rfl, by simp [starts1, (g.others a).1]⟩, fun u a l w b => by simp [at1, ni u a], fun u a => by simp [at1, ni u a]⟩⟩
  · have := cn (·.lends)
    rw [ti] at this; simp only [Option.any_some, hl, Bool.toNat_false, Nat.add_zero] at this
    exact this
  · have := cn (·.worker)
    rw [ti] at this; simp only [Option.any_some] at this
    unfold withTask coming
    show _ + (Q.back + 0) + ((Q.line ++ []).filter _).length = _
    rw [List.append_nil]; omega
  · have := cn (fun h => h.worker && !h.lends)
    rw [ti] at this; simp only [Option.any_some, hl, Bool.not_false, Bool.and_true] at this
    unfold busy coming
    rw [leaving_tr]
    show _ + (Q.back + 0) + ((Q.line ++ []).filter _).length + (Q.leaving + 0) = _
    rw [List.append_nil, List.map_nil, List.sum_nil]; omega

theorem starts1_keeps (Q : LSt M L V) (t : Tid) {Q' : LSt M L V} (e : Q'.tasks = fun d => starts1 t d (Q.tasks d)) : Keeps Q Q' := fun d => by
  rw [e]; show (starts1 t d (Q.tasks d)).map bare = _
  unfold starts1; split
  · cases Q.tasks d <;> rfl
  · rfl

/-- The thread that begins the `sync` one, in official Lean's state. -/
theorem begunOn_raw (Q : LSt M L V) {l : L} {gs : List (LFr L)} {w : Bool} {k : Nat} :
    (begunOn Q i t l gs w).raw P k none = on (({ Q with tasks := fun d => starts1 t d (Q.tasks d) } : LSt M L V).raw P k none) i (.runs (some t) l :: gs.filterMap LFr.abs) w none := by
  rw [on_is (List.cons_ne_nil _ _)]
  simp only [raw, tr, id, Nat.add_zero]
  congr 1; funext j
  simp only [upd, at1]
  split
  · simp [LSt.thread, LFr.abs]
  · rfl

theorem begunOn_mark (Q : LSt M L V) (c : Bool) {l : L} {gs : List (LFr L)} {w : Bool} : begunOn (Q.markIf c) i t l gs w = (begunOn Q i t l gs w).markIf c := by
  cases c with
  | false => rfl
  | true =>
    show begunOn Q.mark i t l gs w = (begunOn Q i t l gs w).mark
    simp only [LSt.mark, tr, id, List.append_nil, Nat.add_zero]
    congr 1; funext j
    simp only [at1, markTh]; split <;> rfl

/-- What's asked where `t` is the first `sync` one: `ls0` are through by then, `l1` stands before it in its list and `q` behind it. -/
structure First (P : Prog M L V) (Q : LSt M L V) (i : Thr) (t : Tid) (now : List Tid) (gs : List (LFr L)) (w : Bool) (l : L) (loc : Tid → Option Place) : Prop where
  good : Q.GoodAt P (t :: now) loc
  line : Q.line = []
  thread : Q.threads i = some { frames := gs, worker := w }
  task : ∃ x f c, Q.tasks t = some x ∧ x.dead = false ∧ x.kind = .sync ∧ x.code = some (f, c) ∧ c (f.bind fun f => (Q.tasks f).bind (·.val)) = l
  plain : ∀ u ∈ now, Q.isSync u = false

/-- The state in which `t` has begun and all others are handed on; `Q.none_`: whether official Lean makes a worker for those that are queued. -/
abbrev handed (Q : LSt M L V) (i : Thr) (t : Tid) (now : List Tid) (gs : List (LFr L)) (w : Bool) (l : L) : LSt M L V :=
  now.foldl (fun s t => s.hand (Q.none_ false) t) (begunOn Q i t l gs w)

/-- **Official Lean goes up to the `sync` one, and it begins:** the last of these steps is its thread's. -/
theorem upto_sync {ls0 ls' : List (List Tid)} {l1 q : List Tid} {gs : List (LFr L)} {w : Bool} {belowA : List (Frame L)} {l : L}
    (F : Q.First P i t (ls0.flatten ++ l1) gs w l loc) (fr : gs.filterMap LFr.abs = .hands q :: (ls'.map .hands ++ belowA)) {lk : Option Holder} (ml : Mine (Q.raw P 0 none) i w lk) :
    ∃ k', By P (.thread i) (loops (Q.raw P 0 none) i (ls0 ++ (l1 ++ t :: q) :: ls') belowA w lk) (((handed Q i t (ls0.flatten ++ l1) gs w l).markIf (!ls0.isEmpty)).raw P k' none) ∧
      k' ≤ (handed Q i t (ls0.flatten ++ l1) gs w l).made ∧ (handed Q i t (ls0.flatten ++ l1) gs w l).made - k' = Q.made := by
  obtain ⟨g, line, ti, ⟨x, f, c, tx, hd, hk, hc, hl⟩, ns⟩ := F
  have il : i ≤ Q.nextTask := Nat.le_of_not_lt fun q => by have := g.threads i q; rw [ti] at this; cases this
  have oth := fun u (hu : u ∈ ls0.flatten ++ l1) => g.others (.inr hu)
  have nd := List.nodup_cons.mp (g.nodup .limbo)
  have aside : Q.Aside i w false := ⟨il, by rw [ti]; simp, by rw [ti]; rfl⟩
  have free : Q.Free i (ls0.flatten ++ l1) := ⟨nd.2, fun u hu => by
    obtain ⟨y, hy, _, _, hcb⟩ := g.task u _ ((g.mem .limbo u).mp (List.mem_cons_of_mem _ hu))
    obtain ⟨_, a2, a3⟩ := oth u hu
    have ni : u + 1 ≠ i := fun e => by rw [e, ti] at a2; cases a2
    exact ⟨ni, a3, y, hy, fun hd => CanBegin.code hcb hd, a2⟩⟩
  obtain ⟨k', o', lk', ml', fo, k1, k2, _, _, _, as⟩ := upto_followed (P := P) i belowA w false (Q.none_ false) t q ls' l1 ls0 Q 0 none lk ml g.toShape line aside free ns
    (Nat.zero_le _) (none_is false)
  have nq : ∀ p, t ∉ Q.queue p := fun p h => (g.others (.inl (.inl ⟨p, h⟩))).1 rfl
  have t1 : ((ls0.flatten ++ l1).foldl (fun s t => s.hand (Q.none_ false) t) Q).tasks t = some x := (hands_other (Q.none_ false) _ nd.1 nq).1.trans tx
  have kp := hands_keeps (Q.none_ false) (late := false) (ls0.flatten ++ l1) Q
  have ⟨se, hi⟩ := begunOn_sees g ti rfl l gs
  have com := (hands_tr hi (Q.none_ false) (late := false) (ls0.flatten ++ l1) se fun u hu => .inr hu).1
  generalize hY : (ls0.flatten ++ l1).foldl (fun s t => s.hand (Q.none_ false) t) Q = Y at ml' fo k1 k2 t1 kp com as
  have tq : (Y.markIf (!ls0.isEmpty)).tasks = Y.tasks := by cases !ls0.isEmpty <;> rfl
  have hb : (Y.markIf (!ls0.isEmpty)).begins t = some (({ Y.markIf (!ls0.isEmpty) with tasks := fun d => starts1 t d (Y.tasks d) } : LSt M L V), l) := by
    have := begins_is (Q := Y.markIf (!ls0.isEmpty)) (t := t) (x := x) (by rw [tq]; exact t1) hc
    rw [this, tq]
    have v : (f.bind fun f => (Y.tasks f).bind (·.val)) = f.bind fun f => (Q.tasks f).bind (·.val) := by cases f with
      | none => rfl
      | some f => exact kp.val f
    rw [v, hl]
  have st1 := enqueue_sync (P := P) (k := k') (o := o') (i := i) (F0 := .hands (t :: q) :: (ls'.map .hands ++ belowA)) (by rw [tq]; exact t1) hd hk hb (by simp) (.hands q :: (ls'.map .hands ++ belowA)) w lk'
  have mv := handing_moves (P := P) ((Y.markIf (!ls0.isEmpty)).raw P k' o') i t q (ls'.map .hands ++ belowA) w ml'
  have step := mv.trans ((handsOne_live (by rw [show ((Y.markIf (!ls0.isEmpty)).raw P k' o').tasks t = Y.tasks t by rw [← tq]; rfl, t1]; simp [hd])).trans st1)
  have e1 : on ((({ Y.markIf (!ls0.isEmpty) with tasks := fun d => starts1 t d (Y.tasks d) } : LSt M L V)).raw P k' none) i (.runs (some t) l :: .hands q :: (ls'.map .hands ++ belowA)) w none =
      ((handed Q i t (ls0.flatten ++ l1) gs w l).markIf (!ls0.isEmpty)).raw P k' none := by
    have com' : handed Q i t (ls0.flatten ++ l1) gs w l = begunOn Y i t l gs w := com
    rw [com', ← begunOn_mark, begunOn_raw, tq, fr]
  rw [e1] at step
  have cl : Calm P (handing ((Y.markIf (!ls0.isEmpty)).raw P k' o') i (t :: q) (ls'.map .hands ++ belowA) w lk') (.thread i) := by
    -- `t` has no thread yet, and none of the others is it
    have t0 : Q.threads (t + 1) = none := g.own t _ ((g.mem .limbo t).mp (List.mem_cons_self ..)) (by simp)
    have ap := (hands_apart (j := t + 1) (Q.none_ false) (late := false) (ls0.flatten ++ l1) (s := Q) (fun p u hu e => nq p (Nat.succ.inj e ▸ hu)) fun u hu e => nd.1 (Nat.succ.inj e ▸ hu)).2
    rw [hY] at ap
    refine on_calm ?_ fun u hu => ?_
    · have : (Y.markIf (!ls0.isEmpty)).nextTask = Y.nextTask := by cases !ls0.isEmpty <;> rfl
      show i ≤ (Y.markIf (!ls0.isEmpty)).nextTask
      rw [this]; exact as.1
    · cases hu; right
      show ((Y.markIf (!ls0.isEmpty)).threads (t + 1)).bind _ = none
      have : (Y.markIf (!ls0.isEmpty)).threads (t + 1) = none := by
        cases !ls0.isEmpty with
        | false => exact ap.trans t0
        | true => show (Y.threads (t + 1)).map _ = none; rw [ap, t0]; rfl
      rw [this]; rfl
  have md : (handed Q i t (ls0.flatten ++ l1) gs w l).made = Y.made := by
    have com' : handed Q i t (ls0.flatten ++ l1) gs w l = begunOn Y i t l gs w := com
    rw [com']; rfl
  exact ⟨k', Follows.by_ fo (.one step (.inr (ml'.quiet (by simp))) cl), by rw [md]; exact k1, by rw [md, k2]; exact Nat.sub_zero _⟩

/-- The state after that hold: the others are handed on, and what can start has. -/
abbrev after1 (Q : LSt M L V) (i : Thr) (t : Tid) (now : List Tid) (gs : List (LFr L)) (w : Bool) (l : L) : LSt M L V :=
  (begunOn Q i t l gs w).works1 { free := now, settle := false }

theorem after1_is {gs : List (LFr L)} {w : Bool} {l : L} (F : Q.First P i t now gs w l loc) :
    after1 Q i t now gs w l = starts.go (handed Q i t now gs w l).queued (handed Q i t now gs w l) := by
  have ⟨se, _⟩ := begunOn_sees F.good F.thread rfl l gs
  have w1 := works1_is (s := begunOn Q i t l gs w) now false
  rw [show (begunOn Q i t l gs w).none_ false = Q.none_ false from se.none_ false] at w1
  exact w1

/-- **Then the idle workers come,** and each takes what it may. -/
theorem idle_come {gs : List (LFr L)} {w : Bool} {l : L} (F : Q.First P i t now gs w l loc) (gD : (begunOn Q i t l gs w).GoodAt P now loc2) (told : Bool) {k' : Nat}
    (hk : (handed Q i t now gs w l).made - k' = Q.made) (hm : k' ≤ (handed Q i t now gs w l).made) :
    Follows P (((handed Q i t now gs w l).markIf told).raw P k' none) (((after1 Q i t now gs w l).markIf told).raw P) ∧
      (∃ loc3, (after1 Q i t now gs w l).GoodAt P [] loc3) ∧ (after1 Q i t now gs w l).line = [] ∧ (after1 Q i t now gs w l).Settled := by
  have ld : ∀ u ∈ now, (begunOn Q i t l gs w).isSync u = false := fun u hu => ((starts1_keeps Q t rfl).isSync u).trans (F.plain u hu)
  obtain ⟨loc3, g3, w3, _⟩ := GoodAt.hands (Q.none_ false) (late := false) now (lim := []) (by rw [List.append_nil]; exact gD) ld
  have lD : (begunOn Q i t l gs w).line = [] := then_line.trans F.line
  have l3 : (handed Q i t now gs w l).line = [] := (hands_line _ _ _).trans lD
  have ⟨se, _⟩ := begunOn_sees F.good F.thread rfl l gs
  have wD : (begunOn Q i t l gs w).withTask = Q.withTask := se.withTask
  have e := after1_is F
  have lW : (after1 Q i t now gs w l).line = [] := (works1_line ..).trans lD
  refine ⟨?_, by rw [e]; exact g3.starts _, lW, by rw [e]; exact starts_leaves _ (Nat.le_refl _) g3.toQueue⟩
  have m1 : ((handed Q i t now gs w l).markIf told).withTask = (handed Q i t now gs w l).withTask := by cases told; rfl; exact mark_same.1
  have m2 : ((handed Q i t now gs w l).markIf told).made = (handed Q i t now gs w l).made := by cases told <;> rfl
  have m3 : ((handed Q i t now gs w l).markIf told).queued = (handed Q i t now gs w l).queued := by cases told <;> rfl
  have m4 : ((handed Q i t now gs w l).markIf told).line = [] := by cases told; exact l3; show _ ++ [] = []; rw [l3]; rfl
  have m5 : ((handed Q i t now gs w l).markIf told).Queue := by
    cases told
    · exact g3.toQueue
    · exact ⟨g3.toQueue.1, fun p t ht => by show ((handed Q i _ now gs w l).threads (t + 1)).map _ = none; rw [g3.toQueue.2 p t ht]; rfl⟩
  have q := (drain (P := P) _ ((handed Q i t now gs w l).markIf told) (Nat.le_refl _) (g3.toShape.markIf told) m5 m4 k').1 (by
    rw [m1, m2, w3, wD]
    have := F.good.made
    omega)
  rw [markIf_starts, m3, ← e] at q
  exact q

/-- Those who wait and find no value sleep again. -/
theorem again_told {W : LSt M L V} {loc3 : Tid → Option Place} (gW : W.GoodAt P [] loc3) (lW : W.line = []) (sW : W.Settled) (told : Bool) (na : told = false → W.NoneAsked) :
    Follows P ((W.markIf told).raw P) ((W.tellBy (tellG W.has told true)).raw P) := by
  cases told with
  | false => rw [early_raw (na rfl)]; exact .refl
  | true =>
    have wt := gW.toWaits
    have a := again_mark (P := P) wt.told wt.wait _ wt.over
    have e : hasIt W = tellG W.has true true := by
      funext h; unfold hasIt tellG; simp only [Bool.true_or, Bool.and_true]; rw [Bool.or_comm]
    rw [e] at a
    rw [← a]
    have stm : W.mark.Settled := by
      rcases sW with h | h | h
      · left; unfold idle at *; rw [mark_same.1, mark_same.2.1]; exact h
      · right; left; rw [mark_room]; exact h
      · right; right; refine ⟨?_, h.2⟩; rw [mark_first, h.1]; rfl
    refine agains_followed _ rfl (stm.quiet gW.toShape.mark (by show _ ++ [] = []; rw [lW]; rfl)) (fun j hj => Nat.le_of_not_lt fun q => ?_) _
    have hj : (((W.threads j).map _).bind _).isSome = true := hj
    rw [gW.threads j q] at hj; cases hj

/-- **The whole hold up to a `sync` one.** -/
theorem through_sync {ls0 ls' : List (List Tid)} {l1 q : List Tid} {gs : List (LFr L)} {w : Bool} {belowA : List (Frame L)} {l : L}
    (F : Q.First P i t (ls0.flatten ++ l1) gs w l loc) (fr : gs.filterMap LFr.abs = .hands q :: (ls'.map .hands ++ belowA)) {lk : Option Holder} (ml : Mine (Q.raw P 0 none) i w lk)
    (gD : (begunOn Q i t l gs w).GoodAt P (ls0.flatten ++ l1) loc2) (na : ls0 = [] → Q.NoneAsked) :
    By P (.thread i) (loops (Q.raw P 0 none) i (ls0 ++ (l1 ++ t :: q) :: ls') belowA w lk)
        (((after1 Q i t (ls0.flatten ++ l1) gs w l).tellBy (tellG (after1 Q i t (ls0.flatten ++ l1) gs w l).has (!ls0.isEmpty) true)).raw P) ∧
      (∃ loc3, (after1 Q i t (ls0.flatten ++ l1) gs w l).GoodAt P [] loc3) ∧ (after1 Q i t (ls0.flatten ++ l1) gs w l).line = [] ∧ (after1 Q i t (ls0.flatten ++ l1) gs w l).Settled := by
  obtain ⟨k', by_, k1, k2⟩ := upto_sync F fr ml
  obtain ⟨dr, ⟨loc3, gW⟩, lW, sW⟩ := idle_come F gD (!ls0.isEmpty) k2 k1
  refine ⟨(by_.trans dr).trans (again_told gW lW sW (!ls0.isEmpty) fun e => ?_), ⟨loc3, gW⟩, lW, sW⟩
  -- nobody asks for good who could be told
  have e0 : ls0 = [] := by simpa using e
  have q := na e0
  have nd : (begunOn Q i t l gs w).NoneAsked := fun j h hj hq => by
    have hh : (begunOn Q i t l gs w).has = Q.has := by funext u; rw [has_iff, has_iff]; exact congrArg _ (starts1_val t u _)
    rw [hh]
    by_cases ej : j = i
    · subst ej; rw [then_own] at hj; cases hj; cases hq
    · rw [then_other ej] at hj; exact q j h hj hq
  have lD : (begunOn Q i t l gs w).line = [] := then_line.trans F.line
  exact works1_noneAsked (.inr ⟨_, gD⟩) lD _ (fun u hu => gD.own u _ ((gD.mem .limbo u).mp hu) (by simp)) nd

end Tasks.LSt

#print axioms Tasks.LSt.upto_sync
#print axioms Tasks.LSt.idle_come
#print axioms Tasks.LSt.through_sync
