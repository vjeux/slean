import TasksAsLeans.Upto

/-!
# What a hold needs, from the invariant with the limbo

`GoodAt.toReady` and `GoodAt.toHanded`; whoever's told is told as one change that the line doesn't see (`tellG`).
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s D : LSt M L V} {loc : Tid → Option Place} {i : Thr} {l : List Tid}

theorem abs_isEmpty {T : Table L V} {fs : List (LFr L)} (st : Stack T i fs) : (fs.filterMap LFr.abs).isEmpty = fs.isEmpty := by
  have := Stack.shows st
  rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, this]

theorem GoodAt.toReady (g : D.GoodAt P l loc) (line : D.line = []) {below : List (LFr L)} {w se : Bool} (st : Stack D.tasks i below) (ti : D.threads i = restOf below w)
    (il : i ≤ D.nextTask) (hw : w.toNat = (if below.isEmpty then 0 else w.toNat) + se.toNat) (hm : D.withTask + se.toNat ≤ D.made) : D.Ready P i (below.filterMap LFr.abs) w se := by
  have emp := abs_isEmpty st
  refine ⟨g.toShape, line, ⟨?_, fun y hy => ?_⟩, ⟨il, ?_, ?_⟩, g.toQueue, hm, fun h1 h2 => ?_⟩
  · rw [ti, emp]; unfold restOf
    split
    · rfl
    · next ne =>
      have : (below.filterMap LFr.abs).isEmpty = false := by rw [emp]; simpa using ne
      simp [LSt.thread, this]
  · rw [ti] at hy; obtain ⟨_, rfl⟩ := restOf_some hy; exact ⟨rfl, rfl⟩
  · rw [ti]; unfold restOf
    split
    · next h => rw [h] at hw; simpa using hw.symm
    · next h => simp only [h, Bool.false_eq_true, ↓reduceIte] at hw; simp only [Option.any_some]; omega
  · rw [ti]; unfold restOf; split <;> rfl
  · have : below.isEmpty = true := by rw [← emp, h1]; rfl
    rw [this, h2] at hw
    cases se <;> simp at hw ⊢

theorem GoodAt.toHanded (g : D.GoodAt P l loc) (ns : ∀ u ∈ l, D.isSync u = false) (ni : ∀ u ∈ l, u + 1 ≠ i) : D.Handed i l := by
  have lm : ∀ u ∈ l, loc u = some .limbo := fun u hu => (g.mem .limbo u).mp hu
  refine ⟨⟨g.nodup .limbo, fun u hu => ?_⟩, ns, fun p u hu hq => ?_⟩
  · obtain ⟨x, hx, _, _, hc⟩ := g.task u _ (lm u hu)
    exact ⟨ni u hu, (g.there u).mp (by simp [hx]), x, hx, fun hd => CanBegin.code hc hd, g.own u _ (lm u hu) (by simp)⟩
  · have := (g.mem (.queue p) u).mp hq
    rw [lm u hu] at this; cases this

/-- What's in the limbo is neither in the queue nor in the line. -/
theorem GoodAt.limbo_notHas (g : D.GoodAt P l loc) {u : Tid} (hu : u ∈ l) : ¬ D.Has u := fun h => by
  have lm := (g.mem .limbo u).mp hu
  rcases g.has_loc h with ⟨p, q⟩ | q <;> rw [lm] at q <;> cases q

/-! ## Who's told -/

/-- `b`: whoever waits for one that has its value is told; `e`: at least those who gave up no place. -/
def tellG (has : Tid → Bool) (b e : Bool) (h : LTh L) : Bool := h.told || (h.waits.any (·.any has) && (b || (e && !h.lends)))

theorem tellG_new (has : Tid → Bool) (b e : Bool) : ForNew (L := L) (tellG has b e) := fun _ _ _ => rfl

theorem tells_is (Y : LSt M L V) (b e : Bool) : (Y.tells b).tellsEarly e = Y.tellBy (tellG Y.has b e) := by
  have hh : (Y.tells b).has = Y.has := by unfold LSt.tells; split <;> rfl
  have th : ∀ j, ((Y.tells b).tellsEarly e).threads j = (Y.threads j).map fun h => { h with told := tellG Y.has b e h } := fun j => by
    have t1 : (Y.tells b).threads j = (Y.threads j).map fun h => { h with told := h.told || (h.waits.any (·.any Y.has) && b) } := by
      unfold LSt.tells
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.or_false]; cases Y.threads j <;> rfl
      · simp only [↓reduceIte, Bool.and_true]
        cases Y.threads j with
        | none => rfl
        | some h =>
          simp only [Option.map_some, Option.some.injEq]
          cases h.waits.any (·.any Y.has) <;> simp
    have t2 : ((Y.tells b).tellsEarly e).threads j = ((Y.tells b).threads j).map fun h => { h with told := h.told || (h.waits.any (·.any Y.has) && (e && !h.lends)) } := by
      unfold LSt.tellsEarly
      cases e
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false, Bool.or_false]; cases (Y.tells b).threads j <;> rfl
      · simp only [↓reduceIte, Bool.true_and, hh]
        cases (Y.tells b).threads j with
        | none => rfl
        | some h =>
          simp only [Option.map_some, Option.some.injEq]
          cases (h.waits.any (·.any Y.has) && !h.lends) <;> simp
    rw [t2, t1]
    cases Y.threads j with
    | none => rfl
    | some h =>
      simp only [Option.map_some, Option.some.injEq, tellG]
      cases h.told <;> cases h.waits.any (·.any Y.has) <;> cases b <;> cases e <;> cases h.lends <;> rfl
  have rest : ((Y.tells b).tellsEarly e) = { Y with threads := ((Y.tells b).tellsEarly e).threads } := by
    unfold LSt.tellsEarly LSt.tells; split <;> split <;> rfl
  rw [rest, funext th]
  simp only [tellBy, tr, id, List.append_nil, Nat.add_zero]
  rfl

theorem GoodAt.tellG (g : D.GoodAt P l loc) (b e : Bool) : (D.tellBy (LSt.tellG D.has b e)).GoodAt P l loc := by
  have th : ∀ j, (D.tellBy (LSt.tellG D.has b e)).threads j = (D.threads j).map fun h => { h with told := LSt.tellG D.has b e h } := fun j => rfl
  have ln : (D.tellBy (LSt.tellG D.has b e)).line = D.line := List.append_nil _
  have el : ∀ j (q : List (LFr L) → List Tid), ((D.tellBy (LSt.tellG D.has b e)).threads j).elim [] (fun h => q h.frames) = (D.threads j).elim [] fun h => q h.frames := fun j q => by
    rw [th]; cases D.threads j <;> rfl
  have at' : ∀ pl, (D.tellBy (LSt.tellG D.has b e)).at_ l pl = D.at_ l pl := fun pl => by
    cases pl with
    | line => simp only [at_, ln]
    | left j => exact el j leftOver
    | runs j => exact el j running
    | _ => rfl
  refine ⟨fun pl t => by rw [at']; exact g.mem pl t, fun pl => by rw [at']; exact g.nodup pl, g.task, fun u pl hu hn => by rw [th, g.own u pl hu hn]; rfl, g.over, g.promise,
    g.dead, g.nowhere, g.there, fun j hj => by rw [th, g.threads j hj]; rfl, fun j h hh => ?_, ?_⟩
  · rw [th] at hh
    cases hj : D.threads j with
    | none => rw [hj] at hh; cases hh
    | some y =>
      rw [hj] at hh; simp only [Option.map_some, Option.some.injEq] at hh; subst hh
      have ok := g.thread j y hj
      refine ⟨ok.more, ok.stack, ok.calm, ok.begun, ok.worker, ?_, ok.plain⟩
      have w := ok.waits
      unfold WaitsOk at w ⊢
      show match y.waits with | none => _ | some ts => _
      cases hw : y.waits with
      | none => rw [hw] at w; exact ⟨w.1, by simp [LSt.tellG, hw, w.2.1], w.2.2⟩
      | some ts =>
        rw [hw] at w
        obtain ⟨c, l, fs, hf, h1, h2⟩ := w
        refine ⟨c, l, fs, hf, fun q => ?_, ?_⟩
        · have q' : (y.told || (y.waits.any (·.any D.has) && (b || (e && !y.lends)))) = true := q
          rw [hw] at q'
          rcases Bool.or_eq_true_iff.mp q' with q' | q'
          · exact h1 q'
          · exact (Bool.and_eq_true_iff.mp q').1
        · rcases h2 with ⟨t, k, a, e', p1, p2⟩ | h2
          · refine .inl ⟨t, k, a, e', p1, fun q1 q2 => ?_⟩
            show (y.told || _) = true
            rw [p2 q1 q2, Bool.true_or]
          · exact .inr h2
  · have : (D.tellBy (LSt.tellG D.has b e)).withTask = D.withTask := withTask_same (fun j => by rw [th]; cases D.threads j <;> rfl) rfl ln rfl
    rw [this]; exact g.made

/-- Whether the line is worked off before or after it's the same. -/
theorem tellBy_locked (g : D.GoodAt P l loc) {gg : LTh L → Bool} (hg : ForNew gg) : (D.tellBy gg).locked = D.locked.tellBy gg :=
  locked_tr (tellBy_hidden hg D.Has) id_plain (tellBy_sees gg D.Has (fun p _t ht => .inl ⟨p, ht⟩) fun _t a => g.has_thread a) fun e he _t ht => .inr ⟨e, he, ht⟩

theorem tellBy_settled (g : D.GoodAt P l loc) (gg : LTh L → Bool) (st : D.Settled) : (D.tellBy gg).Settled := by
  have q := tellBy_sees (s := D) gg D.Has (fun p t ht => .inl ⟨p, ht⟩) fun t a => g.has_thread a
  exact st.tr q.withTask q.busy

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.toReady
#print axioms Tasks.LSt.GoodAt.tellG
#print axioms Tasks.LSt.tellBy_locked
