import TasksAsLeans.Hold

/-!
# Who's told, and when his place is given back

`tellBy g` changes for each thread only whether it has been told. It makes no difference for the manager when that's done.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V}

def tellTh (g : LTh L → Bool) (_ : Thr) (h : Option (LTh L)) : Option (LTh L) := h.map fun h => { h with told := g h }
def tellBy (g : LTh L → Bool) (s : LSt M L V) : LSt M L V := s.tr (fun _ x => x) (tellTh g) id [] 0 0

/-- A new thread has been told nothing. -/
def ForNew (g : LTh L → Bool) : Prop := ∀ f w b, g { frames := f, worker := w, ready := b } = false

theorem tellTh_any {g : LTh L → Bool} (p : LTh L → Bool) (hp : ∀ h b, p { h with told := b } = p h) (j : Thr) (h : Option (LTh L)) :
    (tellTh g j h).any p = h.any p := by unfold tellTh; cases h <;> simp [hp]

theorem tellBy_hidden {g : LTh L → Bool} (hg : ForNew g) (A : Tid → Prop) : Hidden (L := L) (V := V) (fun _ x => x) (tellTh g) A where
  no := fun _ _ => rfl
  yes := fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩
  new := fun t _ l w b => by have := hg [.runs (some t) l] w b; simp [tellTh, this]
  own := fun t _ => by have := hg [.starts t] false true; simp [tellTh, this]

theorem tellBy_sees (g : LTh L → Bool) (A : Tid → Prop) (q : ∀ p, ∀ t ∈ s.queue p, A t) (th : ∀ t, A t → s.threads (t + 1) = none ∧ t < s.nextTask) :
    s.Sees (fun _ x => x) (tellTh g) id [] 0 0 A where
  queue := q
  from_ := fun _ _ _ _ _ _ _ => rfl
  lent := by unfold LSt.count tr; simp only [tellTh_any (fun h => h.lends) fun _ _ => rfl]; rfl
  withTask := by unfold LSt.withTask LSt.count LSt.coming tr; simp only [tellTh_any (fun h => h.worker) fun _ _ => rfl, List.append_nil, Nat.add_zero]
  busy := by unfold LSt.busy LSt.count LSt.coming LSt.leaving tr; simp only [tellTh_any (fun h => h.worker && !h.lends) fun _ _ => rfl, List.append_nil, Nat.add_zero, List.map_nil, List.sum_nil]
  thread := fun t a => by rw [(th t a).1]; rfl
  less := fun t a => (th t a).2

theorem id_plain : Plain (fun (_ : Tid) (x : Option (Task L V)) => x) := fun _ _ => rfl

/-- What a thread that waits and has given up its place is at. -/
structure Lends (P : Prog M L V) (s : LSt M L V) (h : LTh L) : Prop where
  at_ : ∃ t c l k fs, h.frames = .runs c l :: fs ∧ P.act l = .wait t k ∧ h.waits = some [t] ∧ s.pool c = true ∧ (h.told = true → s.has t = true) ∧ h.asked = false

theorem lends_thread {h : LTh L} (g : s.Lends P h) (e : h.lends = true) : ∃ t c l k fs, h.frames = .runs c l :: fs ∧ P.act l = .wait t k ∧
    s.thread P h = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := h.worker, waits := some [t], lends := true, told := h.told } ∧
    (∀ v, (s.tasks t).bind (·.val) = some v → s.thread P { h with lends := false } = some { frames := .runs c (k v) :: fs.filterMap LFr.abs, worker := h.worker }) ∧
    (h.told = true → s.has t = true) := by
  obtain ⟨t, c, l, k, fs, hf, a, hw, pc, ht, hq⟩ := g.at_
  refine ⟨t, c, l, k, fs, hf, a, ?_, fun v hv => ?_, ht⟩
  · simp [LSt.thread, hf, hw, LFr.abs, e]
  · simp [LSt.thread, hf, hw, LFr.abs, a, pc, hv, hq]

/-- The threads below `n` have their places back, if they've been told. -/
def givesTo (s : LSt M L V) (n : Nat) : LSt M L V :=
  { s with threads := fun i => if i < n then (s.threads i).map (fun h => if h.told then { h with lends := false } else h) else s.threads i }

/-- **Those who have been told have their places back and go on:** a step of each of them. -/
theorem givesTo_any (p : LTh L → Bool) (hp : ∀ h, p { h with lends := false } = p h) (n : Nat) (j : Thr) : ((s.givesTo n).threads j).any p = (s.threads j).any p := by
  simp only [givesTo]
  split
  · cases s.threads j with
    | none => rfl
    | some h => simp only [Option.map_some, Option.any_some]; split; exact hp h; rfl
  · rfl

theorem givesTo_shape (g : ∀ i h, s.threads i = some h → h.lends = true → s.Lends P h) (sh : s.Shape P) (n : Nat) : (s.givesTo n).Shape P := fun j y hy => by
  have e : (s.givesTo n).thread P y = s.thread P y := rfl
  rw [e]
  simp only [givesTo] at hy
  split at hy
  · cases hj : s.threads j with
    | none => rw [hj] at hy; cases hy
    | some h =>
      rw [hj] at hy; simp only [Option.map_some, Option.some.injEq] at hy; subst hy
      split
      · next ht =>
        cases hl : h.lends with
        | false => have : ({ h with lends := false } : LTh L) = h := by cases h; simp_all
                   rw [this]; exact sh j h hj
        | true =>
          obtain ⟨t, c', l, k, fs, hf, a, h1, h2, h3⟩ := lends_thread (g j h hj hl) hl
          have hv := h3 ht
          rw [has_iff] at hv
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
          rw [h2 v hv]; simp
      · exact sh j h hj
  · exact sh j y hy

/-- Whoever has his place back makes no place free. -/
theorem givesTo_settled (st : s.Settled) (n : Nat) : (s.givesTo n).Settled := by
  have w : (s.givesTo n).withTask = s.withTask := withTask_same (givesTo_any (fun h => h.worker) (fun _ => rfl) n) rfl rfl rfl
  have more : s.count (fun h => h.worker && !h.lends) ≤ (s.givesTo n).count (fun h => h.worker && !h.lends) := by
    unfold count
    show _ ≤ ((List.range (s.nextTask + 1)).filter _).length
    have : ∀ l : List Nat, (l.filter fun i => (s.threads i).any fun h => h.worker && !h.lends).length ≤
        (l.filter fun i => ((s.givesTo n).threads i).any fun h => h.worker && !h.lends).length := fun l => by
      induction l with
      | nil => exact Nat.le_refl _
      | cons j l ih =>
        have one : (s.threads j).any (fun h => h.worker && !h.lends) = true → ((s.givesTo n).threads j).any (fun h => h.worker && !h.lends) = true := fun h => by
          simp only [givesTo]
          split
          · cases hj : s.threads j with
            | none => rw [hj] at h; cases h
            | some y =>
              rw [hj] at h
              simp only [Option.map_some, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
              split
              · exact ⟨h.1, rfl⟩
              · exact h
          · exact h
        simp only [List.filter_cons]
        cases h1 : (s.threads j).any (fun h => h.worker && !h.lends) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; split; exact Nat.le_succ_of_le ih; exact ih
        | true => simp only [one h1, ↓reduceIte, List.length_cons]; omega
    exact this _
  have b : s.busy ≤ (s.givesTo n).busy := by
    unfold busy; show _ + s.back + s.coming + s.leaving ≤ _ + s.back + s.coming + s.leaving; omega
  rcases st with h | h | h
  · left; unfold idle at *; rw [w]; exact h
  · right; left
    unfold room at *
    show (s.shut || decide (_ < s.max + s.returning)) = false
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    exact ⟨h.1, by omega⟩
  · exact .inr (.inr ⟨first_none (a := s) rfl h.1, h.2⟩)

theorem givesTo_followed (e : s.line = []) (st : s.Settled) (g : ∀ i h, s.threads i = some h → h.lends = true → s.Lends P h) (sh : s.Shape P)
    (il : ∀ j, (s.threads j).isSome = true → j ≤ s.nextTask) : ∀ n, Follows P (s.raw P) ((s.givesTo n).raw P)
  | 0 => by
    have : s.givesTo 0 = s := by simp [givesTo]
    rw [this]; exact .refl
  | n + 1 => by
    refine (givesTo_followed e st g sh il n).trans ?_
    have next : ∀ y : Option (LTh L), y = (s.threads n).map (fun h => if h.told then { h with lends := false } else h) →
        s.givesTo (n + 1) = { s.givesTo n with threads := upd (s.givesTo n).threads n y } := fun y e => by
      simp only [givesTo]
      congr 1; funext i
      simp only [upd]
      by_cases e1 : i = n
      · subst e1; simp [e]
      · have : i < n + 1 ↔ i < n := lt_succ_of_ne i n e1
        simp [e1, this]
    have at_ : (s.givesTo n).threads n = s.threads n := by simp [givesTo]
    cases ht : s.threads n with
    | none =>
      have : s.givesTo (n + 1) = s.givesTo n := by
        rw [next none (by simp [ht])]
        have : upd (s.givesTo n).threads n none = (s.givesTo n).threads := by
          funext i; simp only [upd]; split
          · next e => subst e; rw [at_, ht]
          · rfl
        rw [this]
      rw [this]; exact .refl
    | some x =>
      rw [next (some (if x.told then { x with lends := false } else x)) (by simp only [ht, Option.map_some])]
      by_cases c : x.told = true ∧ x.lends = true
      · obtain ⟨t, c', l, k, fs, hf, a, h1, h2, h3⟩ := lends_thread (g n x ht c.2) c.2
        have hv := h3 c.1
        rw [has_iff] at hv
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
        have o1 : ((s.givesTo n).raw P).threads n = some { frames := .runs c' l :: fs.filterMap LFr.abs, worker := x.worker, waits := some [t], lends := true, told := x.told } := by
          show ((s.givesTo n).threads n).bind _ = _
          rw [at_, ht]; exact h1
        refine .one (k := ⟨il n (by rw [ht]; rfl), fun h hh hw => by rw [o1] at hh; cases hh; cases hw⟩) (.thread n) ?_ (.inr ((givesTo_settled st n).quiet (givesTo_shape g sh n) e))
        have o2 : (((s.givesTo n).raw P).tasks t).bind (·.val) = some v := hv
        have o3 : (((s.givesTo n).raw P).tasks t).any (·.val.isSome) = true := by
          show (s.tasks t).any _ = true
          cases hx : s.tasks t with
          | none => simp [hx] at hv
          | some y => simp only [hx, Option.bind_some] at hv; simp [hv]
        have o4 : ((s.givesTo n).raw P).lock = none := rfl
        have fnd : ([t] : List Tid).find? (fun t => (((s.givesTo n).raw P).tasks t).any (·.val.isSome)) = some t := by simp [List.find?, o3]
        simp only [Official.moves, Official.step, o1, Option.bind_eq_bind, Option.bind_some, c.1, o4, fnd, a, o2, Option.isNone_none, Bool.and_self,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [State.goes, o1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
        simp only [raw]
        congr 2
        funext i
        simp only [upd]
        split
        · next e =>
          subst e
          have h4 := h2 v hv
          rw [c.1] at h4
          exact h4.symm
        · rfl
      · have : (if x.told then { x with lends := false } else x) = x := by
          cases h1 : x.told
          · simp
          · have h2 : x.lends = false := by simpa [h1] using c
            simp only [↓reduceIte]; cases x; simp_all
        rw [this]
        have : upd (s.givesTo n).threads n (some x) = (s.givesTo n).threads := by
          funext i; simp only [upd]; split
          · next e => subst e; rw [at_, ht]
          · rfl
        rw [this]; exact .refl

end Tasks.LSt

#print axioms Tasks.LSt.givesTo_followed
