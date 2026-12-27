import TasksAsLeans.Sync

/-!
# What an end leaves: slean's side

`finish_ours`: after a change `φ` of the tasks and the thread `i`, with `now` handed in and whoever may be told told, the invariant holds, and with the line worked
off the state is that of the change made on the state with the line worked off, and the entry done.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place} {i : Thr}
  {φ : Tid → Option (Task L V) → Option (Task L V)} {h : Option (LTh L)} {now : List Tid} {se : Bool}

theorem tr_then (s : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) (i : Thr) (h : Option (LTh L)) (ext : List Entry) :
    s.tr φ (at1 i h) id ext 0 0 = { s.then_ φ i h 0 0 with line := (s.then_ φ i h 0 0).line ++ ext } := by
  simp only [tr, List.append_nil]

/-- What's in the line starts what it would have started, though somebody is told by the step. -/
theorem Hides.past_told (g : s.GoodAt P [] loc) {ext : List Entry} (d : s.Hides φ i h ext 0 0) {j : Thr} (nj : j ≠ i) (b1 e1 : Bool) :
    Past j s (((s.tr φ (at1 i h) id ext 0 0).tells b1).tellsEarly e1) := by
  rw [tells_is]
  have q := tellG_new (L := L) (s.tr φ (at1 i h) id ext 0 0).has b1 e1
  generalize tellG (s.tr φ (at1 i h) id ext 0 0).has b1 e1 = q0 at q ⊢
  have se := d.sees (m := id) g
  obtain ⟨h0, hi, _⟩ := d.thread
  have ni : ∀ t, s.Has t → t + 1 ≠ i := fun t a e => by have := (g.has_thread a).1; rw [e, hi] at this; cases this
  have e : (s.tr φ (at1 i h) id ext 0 0).tellBy q0 = s.tr φ (fun k y => tellTh q0 k (at1 i h k y)) id ext 0 0 := by simp only [tellBy, tr, id, List.append_nil, Nat.add_zero]
  have cn : ∀ p : LTh L → Bool, (∀ h b, p { h with told := b } = p h) → (s.tr φ (fun k y => tellTh q0 k (at1 i h k y)) id ext 0 0).count p = (s.tr φ (at1 i h) id ext 0 0).count p := fun p hp => by
    unfold count; congr 2; funext k; exact tellTh_any p hp k _
  rw [e]
  refine ⟨φ, _, id, ext, 0, 0, s.Has, rfl, ⟨d.no, d.yes, fun t a l w b => ?_, fun t a => ?_⟩, d.plain, ⟨se.queue, se.from_, ?_, ?_, ?_, fun t a => ?_, se.less⟩, fun e he t ht => .inr ⟨e, he, ht⟩, fun y => ?_⟩
  · have z := q [.runs (some t) l] w b; simp [at1, ni t a, tellTh, z]
  · have z := q [.starts t] false true; simp [at1, ni t a, tellTh, z]
  · rw [cn _ fun _ _ => rfl]; exact se.lent
  · have := se.withTask; unfold withTask at *; rw [cn _ fun _ _ => rfl]; exact this
  · have := se.busy; unfold busy at *; rw [cn _ fun _ _ => rfl]; exact this
  · show tellTh q0 _ (at1 i h (t + 1) (s.threads (t + 1))) = _
    rw [show at1 i h (t + 1) (s.threads (t + 1)) = s.threads (t + 1) by simp [at1, ni t a], (g.has_thread a).1]; rfl
  · simp [at1, nj, tellTh]

theorem finish_ours (g : s.Inv P) (d : s.Hides φ i h (endEntry now se) 0 0) (gQ : ∃ loc, (s.then_ φ i h 0 0).GoodAt P now loc)
    (ns : ∀ u ∈ now, (s.then_ φ i h 0 0).isSync u = false) (hm : (s.then_ φ i h 0 0).withTask + se.toNat ≤ (s.then_ φ i h 0 0).made)
    (vl : ∀ u, (φ u (s.locked.tasks u)).bind (·.val) = (φ u (s.tasks u)).bind (·.val)) (b1 e1 : Bool) :
    (((s.tr φ (at1 i h) id (endEntry now se) 0 0).tells b1).tellsEarly e1).Inv P ∧
      (((s.tr φ (at1 i h) id (endEntry now se) 0 0).tells b1).tellsEarly e1).abs P =
        (((s.locked.then_ φ i h 0 0).works1 { free := now, settle := se }).tellBy (tellG (s.locked.then_ φ i h 0 0).has b1 e1)).raw P := by
  obtain ⟨⟨loc, gg⟩, still⟩ := g
  obtain ⟨loc1, gQ⟩ := gQ
  obtain ⟨loc2, gY⟩ := gQ.handsIn se ns hm
  rw [← tr_then] at gY
  have line := locked_line s
  have eS : ({ s.locked.tr φ (at1 i h) id (endEntry now se) 0 0 with line := [] } : LSt M L V) = s.locked.then_ φ i h 0 0 := by
    simp only [tr, line, List.append_nil]
  -- nothing could start before it's told
  have sY : (s.tr φ (at1 i h) id (endEntry now se) 0 0).line = [] → (s.tr φ (at1 i h) id (endEntry now se) 0 0).Settled := fun hl => by
    have l0 : s.line = [] ∧ endEntry now se = [] := List.append_eq_nil_iff.mp hl
    rw [l0.2] at d ⊢
    exact d.settled gg (still l0.1)
  have iY : (s.tr φ (at1 i h) id (endEntry now se) 0 0).Inv P := ⟨⟨loc2, gY⟩, sY⟩
  have hh : (s.tr φ (at1 i h) id (endEntry now se) 0 0).has = (s.locked.then_ φ i h 0 0).has := by
    funext u; rw [has_iff, has_iff]; exact congrArg _ (vl u).symm
  have lk : (s.tr φ (at1 i h) id (endEntry now se) 0 0).locked = (s.locked.then_ φ i h 0 0).works1 { free := now, settle := se } := by
    have q := d.locked (m := id) gg
    by_cases he : endEntry now se = []
    · have st := iY.locked
      rw [he] at q st ⊢
      rw [q] at st ⊢
      have n0 : now = [] ∧ se = false := by
        unfold endEntry at he
        split at he
        · next c => simpa using c
        · cases he
      rw [n0.1, n0.2, works1_is, List.foldl_nil]
      exact (starts_settled _ st).symm
    · have e2 : endEntry now se = [{ free := now, settle := se }] := by unfold endEntry at he ⊢; split <;> simp_all
      rw [q]
      rw [e2] at eS ⊢
      simp only [locked.go]
      rw [eS]
  refine ⟨?_, ?_⟩
  · rw [tells_is]
    refine ⟨⟨loc2, gY.tellG b1 e1⟩, fun hl => ?_⟩
    have hl' : (s.tr φ (at1 i h) id (endEntry now se) 0 0).line = [] := by simpa [tellBy, tr] using hl
    exact tellBy_settled gY _ (sY hl')
  · rw [tells_is, abs_raw, tellBy_locked gY (tellG_new _ _ _), lk, hh]

/-! ## The frames -/

theorem abs_left {_T : Table L V} (fs : List (LFr L)) : fs.filterMap LFr.abs = (Line.left fs).1.map .hands ++ (Line.left fs).2.filterMap LFr.abs := by
  have ⟨le, _⟩ := left_is fs
  conv => lhs; rw [le]
  rw [List.filterMap_append]; congr 1
  rw [List.filterMap_map]
  exact List.filterMap_eq_map (f := Frame.hands) ▸ rfl

theorem left_runs (fs : List (LFr L)) : running fs = running (Line.left fs).2 := (left_running fs).symm

/-- `on` replaces the thread `i`, whatever it was. -/
theorem on_then (S : LSt M L V) (h h' : Option (LTh L)) (F : List (Frame L)) (w : Bool) (lk : Option Holder) :
    on ((S.then_ φ i h 0 0).raw P 0 none) i F w lk = on ((S.then_ φ i h' 0 0).raw P 0 none) i F w lk := by
  simp only [on, raw]
  congr 1; funext j
  simp only [upd]
  split
  · rfl
  · next n => rw [then_other n, then_other n]; rfl

theorem mine_then (S : LSt M L V) (h h' : Option (LTh L)) (w : Bool) (lk : Option Holder) (ml : Mine ((S.then_ φ i h 0 0).raw P 0 none) i w lk) :
    Mine ((S.then_ φ i h' 0 0).raw P 0 none) i w lk := by
  unfold Mine at *
  rw [on_then S h' h]; exact ml

end Tasks.LSt

#print axioms Tasks.LSt.finish_ours
#print axioms Tasks.LSt.on_then
