import TasksAsLeans.Spawn

/-! # `Task.spawn`, `Task.map` and `Task.bind`, as slean's step has them -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

theorem spawn_done (g : s.Inv P) (h : s.At i c l fs w) {kind : Kind} {code : L} {k : Tid → L} (a : P.act l = .spawn kind code k) :
    ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc0, g0⟩ := g.good
  have hn := (g0.unused (Nat.le_refl s.nextTask)).2.1
  have h' : s.threads i = _ := h
  have hf : s.Fits ({ kind, code := some (none, fun _ => code) } : Task L V) none (fun _ => code) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun u e => (nomatch e)⟩
  have lean : ∀ S : LSt M L V, S.At i c l fs w → S.nextTask = s.nextTask → Keeps s S → Official.moves P (S.raw P) (.thread i) =
      (Official.enqueue (newRaw (S.raw P) s.nextTask ({ kind, code := some (none, fun _ => code) } : Task L V)) i (.runs c (k s.nextTask) :: fs.filterMap LFr.abs) s.nextTask).bind
        fun a => some (Official.unlock a i) := fun S hS nx _ => by
    have l0 : (S.raw P).lock = none := rfl
    have n0 : (S.raw P).nextTask = s.nextTask := nx
    simp only [Official.moves, Official.step, raw_at hS, Option.bind_eq_bind, Option.bind_some, a, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, n0]
    rfl
  by_cases hk : kind = .sync
  · subst hk
    refine ⟨_, ?_, new_sync_done g h hf rfl (k s.nextTask) lean⟩
    rw [← new_begins h hf hn (k s.nextTask)]
    unfold Line.step
    simp only [h', Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, beq_self_eq_true]
    cases LSt.begins _ s.nextTask <;> rfl
  · refine ⟨_, ?_, new_done g h hf hk (k s.nextTask) lean⟩
    rw [← new_is h]
    unfold Line.step
    have kb : (kind == .sync) = false := by simpa using hk
    simp only [h', Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, kb]
    rfl

/-- `Task.map` or `Task.bind` of a task that has its value. -/
theorem dep_there_done (g : s.Inv P) (h : s.At i c l fs w) {t1 : Tid} {kind : Kind} {code : V → L} {k : Tid → L} {x : Task L V} (a : P.act l = .dep t1 kind code k)
    (hx : s.tasks t1 = some x) (hv : x.val.isSome = true) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc0, g0⟩ := g.good
  have hn := (g0.unused (Nat.le_refl s.nextTask)).2.1
  have h' : s.threads i = _ := h
  have ne : t1 ≠ s.nextTask := fun e => by rw [e, hn] at hx; cases hx
  have hv' : x.val.isNone = false := by cases h1 : x.val <;> simp_all
  have hf : s.Fits ({ kind, code := depCode t1 code (k s.nextTask) } : Task L V) (some t1) (fun v => match v with | some v => code v | none => k s.nextTask) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun u e => by cases e; unfold LSt.has; rw [hx]; exact hv⟩
  have lean : ∀ S : LSt M L V, S.At i c l fs w → S.nextTask = s.nextTask → Keeps s S → Official.moves P (S.raw P) (.thread i) =
      (Official.enqueue (newRaw (S.raw P) s.nextTask ({ kind, code := depCode t1 code (k s.nextTask) } : Task L V)) i (.runs c (k s.nextTask) :: fs.filterMap LFr.abs) s.nextTask).bind
        fun a => some (Official.unlock a i) := fun S hS nx kp => by
    have l0 : (S.raw P).lock = none := rfl
    have n0 : (S.raw P).nextTask = s.nextTask := nx
    obtain ⟨y, hy, vy⟩ : ∃ y, S.tasks t1 = some y ∧ y.val.isSome = true := by
      have q := kp.val t1
      rw [hx] at q
      cases hy : S.tasks t1 with
      | none => rw [hy] at q; simp only [Option.bind_none, Option.bind_some] at q; rw [← q] at hv; cases hv
      | some y => rw [hy] at q; simp only [Option.bind_some] at q; exact ⟨y, rfl, by rw [q]; exact hv⟩
    obtain ⟨v, vy⟩ := Option.isSome_iff_exists.mp vy
    have ty : (S.raw P).tasks t1 = some y := hy
    have key : ∀ nw : Task L V, Official.addDep (({ S.raw P with nextTask := s.nextTask + 1 } : State M L V).setTask s.nextTask nw) i (.runs c (k s.nextTask) :: fs.filterMap LFr.abs) t1 s.nextTask =
        (Official.enqueue (newRaw (S.raw P) s.nextTask nw) i (.runs c (k s.nextTask) :: fs.filterMap LFr.abs) s.nextTask).bind fun a => some (Official.unlock a i) := fun nw => by
      have tq : (({ S.raw P with nextTask := s.nextTask + 1 } : State M L V).setTask s.nextTask nw).tasks t1 = some y := by
        simp only [State.setTask, upd, ne, ↓reduceIte]; exact hy
      unfold Official.addDep
      rw [tq]
      simp only [Option.bind_eq_bind, Option.bind_some, vy]
      rfl
    simp only [Official.moves, Official.step, raw_at hS, Option.bind_eq_bind, Option.bind_some, a, ty, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, n0]
    exact key _
  by_cases hk : kind = .sync
  · subst hk
    refine ⟨_, ?_, new_sync_done g h hf rfl (k s.nextTask) lean⟩
    rw [← new_begins h hf hn (k s.nextTask)]
    unfold Line.step
    simp only [h', Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, hx, hv', beq_self_eq_true]
    cases LSt.begins _ s.nextTask <;> rfl
  · refine ⟨_, ?_, new_done g h hf hk (k s.nextTask) lean⟩
    rw [← new_is h]
    unfold Line.step
    have kb : (kind == .sync) = false := by simpa using hk
    simp only [h', Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, hx, hv', kb]
    rfl

end Tasks.LSt

#print axioms Tasks.LSt.spawn_done
#print axioms Tasks.LSt.dep_there_done
