import TasksAsLeans.EndKinds

/-!
# The steps that end something

A task that gives its value, itself or that of another one; a promise that's resolved; one that has died meanwhile; and what an outer end had left.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L} {c : Option Tid} {l : L} {w : Bool}
  {fs : List (LFr L)} {t : Tid} {x : Task L V}

/-- What's known of a thread that's at `l`. -/
structure Running (s : LSt M L V) (P : Prog M L V) (i : Thr) (c : Option Tid) (l : L) (fs : List (LFr L)) (w : Bool) : Prop where
  thread : s.threads i = some { frames := .runs c l :: fs, worker := w }
  stack : Stack s.tasks i fs
  calm : ∀ f ∈ fs, f.calm = true
  begun : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none

theorem Inv.running (g : s.Inv P) (h : s.At i c l fs w) : s.Running P i c l fs w := by
  obtain ⟨loc, gg⟩ := g.good
  have hi : s.threads i = some { frames := .runs c l :: fs, worker := w } := h
  have ok := gg.thread i _ hi
  refine ⟨hi, ok.stack.tail, ok.calm, fun u hu => ?_⟩
  have := ok.begun
  exact this u (by cases c <;> simp [LSt.running, hu])

/-- The task that a thread is at the end of has begun, and has no value. -/
theorem Inv.itsTask (g : s.Inv P) (h : s.At i (some t) l fs w) : ∃ x, s.tasks t = some x ∧ x.val = none ∧ x.code = none := by
  obtain ⟨loc, gg⟩ := g.good
  have hi : s.threads i = some { frames := .runs (some t) l :: fs, worker := w } := h
  obtain ⟨x, hx, hv, _⟩ := gg.task t _ (gg.runs_there hi (List.mem_cons_self ..))
  obtain ⟨y, hy, hc⟩ := (gg.thread i _ hi).begun t (List.mem_cons_self ..)
  rw [hx] at hy; cases hy
  exact ⟨x, hx, hv, hc⟩

/-- What official Lean's state shows of that thread. -/
theorem at_raw (hi : S.threads i = some { frames := .runs c l :: fs, worker := w }) : (S.raw P).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w } := by
  show (S.threads i).bind _ = _
  rw [hi]; simp [LSt.thread, LFr.abs]

/-- **A task's end:** its value is stored, or it's dead by now. `v`: `ret`, or `retTask` of one that has a value. -/
theorem ends_done (g : s.Inv P) (h : s.At i (some t) l fs w) {v : V} (a : P.act l = .ret v ∨ ∃ t1, P.act l = .retTask t1 ∧ (s.tasks t1).bind (·.val) = some v)
    (na : ∀ s1, Line.step P s i = some s1 → s1.UnTold) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨hi, st, cal, bg⟩ := g.running h
  obtain ⟨x, hx, hv, hc⟩ := g.itsTask h
  have hs : Line.step P s i = Line.end_ s i fs t (if (s.tasks t).any (·.dead) then none else some v) := by
    unfold Line.step
    rcases a with a | ⟨t1, a, hv1⟩
    · simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a]
    · simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, hv1]
  rw [hs] at na ⊢
  -- official Lean's step, with the line worked off
  have mv : ∀ S : LSt M L V, S.threads i = some { frames := .runs (some t) l :: fs, worker := w } → Keeps s S → Official.moves P (S.raw P) (.thread i) =
      (if (S.tasks t).any (·.dead) then some (Official.finish (S.raw P) i (fs.filterMap LFr.abs)) else
        some ((((S.raw P).stores t v).1.holds i).goes i (.hands ((S.raw P).stores t v).2 :: fs.filterMap LFr.abs))) := fun S hS k => by
    have at_ := at_raw (P := P) hS
    have l0 : (S.raw P).lock = none := rfl
    have tq : (S.raw P).tasks = S.tasks := rfl
    rcases a with a | ⟨t1, a, hv1⟩
    · simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, a, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, tq]
      split <;> rfl
    · have hv2 : (S.tasks t1).bind (·.val) = some v := (k.val t1).trans hv1
      simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, a, tq, hv2, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
  cases hd : x.dead with
  | true =>
    have dead : (s.tasks t).any (·.dead) = true := by simp [hx, hd]
    rw [dead] at na ⊢
    simp only [↓reduceIte] at na ⊢
    refine dead_done g hi rfl dead rfl rfl st cal bg (fun S hS dS k => ?_) na
    rw [mv S hS k, dS]; rfl
  | false =>
    have dead : (s.tasks t).any (·.dead) = false := by simp [hx, hd]
    rw [dead] at na ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at na ⊢
    refine value_done g hi rfl hx hv hc rfl (.inl rfl) st cal bg (fun S hS hxS k => ?_) na
    have dS : (S.tasks t).any (·.dead) = false := by simp [hxS, hd]
    rw [mv S hS k, dS, stores_raw hxS]
    simp only [Bool.false_eq_true, ↓reduceIte, State.holds, State.goes, put1, at_raw hS, Option.any_some, List.isEmpty_cons]

/-- **A promise is resolved** that has no value yet. -/
theorem resolve_done (g : s.Inv P) (h : s.At i c l fs w) {v : V} {k : L} (a : P.act l = .resolve t v k) (hp : (s.tasks t).any (·.promise) = true) (no : s.has t = false)
    (na : ∀ s1, Line.step P s i = some s1 → s1.UnTold) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨hi, st, cal, bg⟩ := g.running h
  obtain ⟨loc, gg⟩ := g.good
  cases hx : s.tasks t with
  | none => rw [hx] at hp; cases hp
  | some x =>
    have px : x.promise = true := by simpa [hx] using hp
    have hv : x.val = none := by
      unfold LSt.has at no; rw [hx] at no
      cases hq : x.val with
      | none => rfl
      | some v => simp [hq] at no
    have hc := gg.promise t x hx px
    have ok := gg.thread i _ hi
    have hs : Line.step P s i = Line.end_ s i (.runs c k :: fs) t (some v) := by
      unfold Line.step
      simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, hp, no]
    rw [hs] at na ⊢
    have ru : running (.runs c k :: fs) = running (.runs c l :: fs) := by cases c <;> rfl
    have st2 : Stack s.tasks i (.runs c k :: fs) := by have := ok.stack; cases c <;> exact this
    have bg2 : ∀ u ∈ running (.runs c k :: fs), ∃ x, s.tasks u = some x ∧ x.code = none := fun u hu => ok.begun u (ru ▸ hu)
    have cal2 : ∀ f ∈ LFr.runs c k :: fs, f.calm = true := by simpa [LFr.calm] using cal
    refine value_done g hi rfl hx hv hc (fs := .runs c k :: fs) rfl (.inr ⟨ru.symm, px⟩) st2 cal2 bg2 (fun S hS hxS kp => ?_) na
    have l0 : (S.raw P).lock = none := rfl
    have tq : (S.raw P).tasks = S.tasks := rfl
    simp only [Official.moves, Official.step, at_raw hS, Option.bind_eq_bind, Option.bind_some, a, tq, hxS, Option.any_some, px, hv, l0, Option.isSome_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      stores_raw hxS]
    simp only [State.holds, State.goes, put1, at_raw hS, Option.any_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **What an outer end had left goes on.** -/
theorem leftOver_done (g : s.Inv P) {q : List Tid} (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .hands q :: fs)
    (na : ∀ s1, Line.step P s i = some s1 → s1.UnTold) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  have st := ok.stack; have cal := ok.calm; have bg := ok.begun
  rw [hf] at st cal bg
  have hs : Line.step P s i = Line.end_ s i h0.frames 0 none := by
    unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf]
  rw [hs] at na ⊢
  exact rest_done g hi hw hf st cal bg na

/-- **A dead task whose `bind` would wait** is over. -/
theorem looked_dead (g : s.Inv P) {t1 : Tid} (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .looked t t1 l :: fs)
    (hx : s.tasks t = some x) (dead : x.dead = true) (na : ∀ s1, Line.step P s i = some s1 → s1.UnTold) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  have st := ok.stack; have cal := ok.calm; have bg := ok.begun
  rw [hf] at st cal bg
  have hs : Line.step P s i = Line.end_ s i fs t none := by
    unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hx, dead]
  rw [hs] at na ⊢
  refine dead_done g hi hw (by simp [hx, dead]) (by rw [hf]; rfl) (by rw [hf]; rfl) st.2 cal (fun u hu => bg u (List.mem_cons_of_mem _ hu)) (fun S hS dS k => ?_) na
  have at_ : (S.raw P).threads i = some { frames := .looked t t1 l :: fs.filterMap LFr.abs, worker := h0.worker } := by
    show (S.threads i).bind _ = _
    rw [hS]; simp [LSt.thread, hf, LFr.abs, hw]
  have l0 : (S.raw P).lock = none := rfl
  have tq : (S.raw P).tasks = S.tasks := rfl
  cases hxS : S.tasks t with
  | none => rw [hxS] at dS; cases dS
  | some y =>
    have dy : y.dead = true := by simpa [hxS] using dS
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, tq, hxS, dy]
    rfl

end Tasks.LSt

#print axioms Tasks.LSt.ends_done
#print axioms Tasks.LSt.resolve_done
#print axioms Tasks.LSt.leftOver_done
#print axioms Tasks.LSt.looked_dead
