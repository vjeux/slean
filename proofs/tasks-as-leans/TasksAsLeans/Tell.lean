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

/-- The thread `i`, which is `h`, has its place back. -/
def gives (s : LSt M L V) (i : Thr) (h : LTh L) : LSt M L V := s.setThread i { h with lends := false }

theorem gives_any {i : Thr} {h : LTh L} (hi : s.threads i = some h) (p : LTh L → Bool) (hp : p { h with lends := false } = p h) (j : Thr) : ((s.gives i h).threads j).any p = (s.threads j).any p := by
  simp only [gives, setThread, upd]
  split
  · next e => subst e; rw [hi]; exact hp
  · rfl

theorem gives_shape {i : Thr} {h : LTh L} (hi : s.threads i = some h) (ht : h.told = true) (g : h.lends = true → s.Lends P h) (sh : s.Shape P) : (s.gives i h).Shape P := fun j y hy => by
  have e : (s.gives i h).thread P y = s.thread P y := rfl
  rw [e]
  simp only [gives, setThread, upd] at hy
  split at hy
  · cases hy
    cases hl : h.lends with
    | false => have : ({ h with lends := false } : LTh L) = h := by cases h; simp_all
               rw [this]; exact sh i h hi
    | true =>
      obtain ⟨t, c', l, k, fs, hf, a, h1, h2, h3⟩ := lends_thread (g hl) hl
      have hv := h3 ht
      rw [has_iff] at hv
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
      rw [h2 v hv]; simp
  · exact sh j y hy

theorem count_le {f g : Nat → Bool} (h : ∀ j, f j = true → g j = true) : ∀ l : List Nat, (l.filter f).length ≤ (l.filter g).length
  | [] => Nat.le_refl _
  | j :: l => by
    have ih := count_le h l
    simp only [List.filter_cons]
    cases h1 : f j with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split; exact Nat.le_succ_of_le ih; exact ih
    | true => simp only [h j h1, ↓reduceIte, List.length_cons]; omega

/-- Whoever has his place back makes no place free. -/
theorem gives_settled (st : s.Settled) {i : Thr} {h : LTh L} (hi : s.threads i = some h) : (s.gives i h).Settled := by
  have w : (s.gives i h).withTask = s.withTask := withTask_same (gives_any hi (fun h => h.worker) rfl) rfl rfl rfl
  have more : s.count (fun h => h.worker && !h.lends) ≤ (s.gives i h).count (fun h => h.worker && !h.lends) := by
    refine count_le (fun j q => ?_) _
    simp only [gives, setThread, upd]
    split
    · next e =>
      subst e; rw [hi] at q
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at q ⊢
      exact ⟨q.1, trivial⟩
    · exact q
  have b : s.busy ≤ (s.gives i h).busy := by
    unfold busy; show _ + s.back + s.coming + s.leaving ≤ _ + s.back + s.coming + s.leaving; omega
  rcases st with h | h | h
  · left; unfold idle at *; rw [w]; exact h
  · right; left
    unfold room at *
    show (s.shut || decide (_ < s.max + s.returning)) = false
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    exact ⟨h.1, by omega⟩
  · exact .inr (.inr ⟨first_none (a := s) rfl h.1, h.2⟩)

/-- **One that has been told has its place back and goes on:** a step of official Lean's thread. -/
theorem gives_followed (e : s.line = []) (st : s.Settled) (sh : s.Shape P) {i : Thr} {x : LTh L} (hi : s.threads i = some x) (il : i ≤ s.nextTask) (ht : x.told = true) (hl : x.lends = true)
    (g : s.Lends P x) : Follows P (s.raw P) ((s.gives i x).raw P) := by
  obtain ⟨t, c', l, k, fs, hf, a, h1, h2, h3⟩ := lends_thread g hl
  have hv := h3 ht
  rw [has_iff] at hv
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  have o1 : (s.raw P).threads i = some { frames := .runs c' l :: fs.filterMap LFr.abs, worker := x.worker, waits := some [t], lends := true, told := x.told } := by
    show (s.threads i).bind _ = _
    rw [hi]; exact h1
  refine .one (k := ⟨il, fun h hh hw => by rw [o1] at hh; cases hh; cases hw⟩) (.thread i) ?_ (.inr (st.quiet sh e))
  have o2 : ((s.raw P).tasks t).bind (·.val) = some v := hv
  have o3 : ((s.raw P).tasks t).any (·.val.isSome) = true := by
    show (s.tasks t).any _ = true
    cases hx : s.tasks t with
    | none => simp [hx] at hv
    | some y => simp only [hx, Option.bind_some] at hv; simp [hv]
  have o4 : (s.raw P).lock = none := rfl
  have fnd : ([t] : List Tid).find? (fun t => ((s.raw P).tasks t).any (·.val.isSome)) = some t := by simp [List.find?, o3]
  simp only [Official.moves, Official.step, o1, Option.bind_eq_bind, Option.bind_some, ht, o4, fnd, a, o2, Option.isNone_none, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [State.goes, o1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
  simp only [raw, gives, setThread]
  congr 2
  funext j
  simp only [upd]
  split
  · next e =>
    subst e
    have h4 := h2 v hv
    exact h4.symm
  · rfl

end Tasks.LSt

#print axioms Tasks.LSt.gives_followed
