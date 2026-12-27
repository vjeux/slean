import TasksAsLeans.Pieces

/-!
# What a step of slean's makes of its own thread

`step_own`: afterwards it waits for nothing, or it has just begun to wait: with a place given up, or without.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 s2 : LSt M L V} {i j : Thr} {loc : Tid → Option Place}

/-- The thread `i` waits for nothing, if it's there. -/
def Frees (i : Thr) (s : LSt M L V) : Prop := ∀ h, s.threads i = some h → h.waits = none ∧ h.told = false

namespace Frees

theorem goesAs (fs : List (LFr L)) (w : Bool) : Frees i (s.goesAs i fs w) := fun h hh => by
  simp only [LSt.goesAs, upd, ↓reduceIte] at hh
  split at hh
  · cases hh
  · cases hh; exact ⟨rfl, rfl⟩
theorem goes (fs : List (LFr L)) : Frees i (s.goes i fs) := goesAs fs _
theorem same (g : Frees i s) (h : s1.threads i = s.threads i) : Frees i s1 := fun x hx => g x (h.symm.trans hx)
theorem tells (g : Frees i s) (b : Bool) : Frees i (s.tells b) := by
  unfold LSt.tells; split
  · intro x hx
    dsimp only at hx
    cases h : s.threads i with
    | none => rw [h] at hx; cases hx
    | some y =>
      rw [h, Option.map_some] at hx
      have ⟨q1, q2⟩ := g y h
      simp only [q1, Option.any_none, Bool.false_eq_true, ↓reduceIte] at hx
      cases hx; exact ⟨q1, q2⟩
  · exact g
theorem tellsEarly (g : Frees i s) (b : Bool) : Frees i (s.tellsEarly b) := by
  unfold LSt.tellsEarly; split
  · intro x hx
    dsimp only at hx
    cases h : s.threads i with
    | none => rw [h] at hx; cases hx
    | some y =>
      rw [h, Option.map_some] at hx
      have ⟨q1, q2⟩ := g y h
      simp only [q1, Option.any_none] at hx
      cases hx; exact ⟨q1, q2⟩
  · exact g
theorem gives (g : Frees i s) : Frees i s.gives := fun x hx => by
  have hx : (s.threads i).map _ = some x := hx
  cases h : s.threads i with
  | none => rw [h] at hx; cases hx
  | some y =>
    rw [h, Option.map_some] at hx
    have ⟨q1, q2⟩ := g y h
    simp only [q2, Bool.false_eq_true, ↓reduceIte] at hx
    cases hx; exact ⟨q1, q2⟩
theorem handsOn {φ : Tid → Option (Task L V) → Option (Task L V)} {fs : List (LFr L)} (h : s.handsOn φ i fs = some s1) : Frees i s1 := by
  unfold LSt.handsOn at h
  generalize Line.upTo s (Line.left fs).1 = u at h
  rcases u with ⟨now, _ | ⟨t, rest⟩⟩
  · dsimp only at h
    simp only [Option.some.injEq] at h
    rw [← h]; exact (goesAs _ _).tells _
  · dsimp only at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, _, h⟩ := h
    rw [← h]; exact ((goes _).tells _).tellsEarly _
theorem starts (g : Frees i s) : Frees i s.starts := fun x hx => by
  have e : s.starts = LSt.starts.go s.queued s := by unfold LSt.starts; simp []
  rw [e] at hx; exact new_start _ g hx

theorem end_ {fs : List (LFr L)} {t : Tid} {v : Option V} (ht : v.isSome = true → (s.tasks t).isSome = true) (h : Line.end_ s i fs t v = some s1) : Frees i s1 := by
  cases v with
  | none => rw [end_none] at h; exact handsOn h
  | some v => obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ht rfl); rw [end_some hx] at h; exact handsOn h

end Frees

/-- **After its own step a thread waits for nothing, or it has just begun to wait.** -/
theorem step_own (g : s.Inv P) (e : Line.step P s i = some s1) :
    Frees i s1 ∨ (∃ c l fs w, s.At i c l fs w ∧ ((∃ h, s1.threads i = some h ∧ h.lends = true) ∨
      ∃ ts, ((∃ t k, P.act l = .wait t k ∧ ts = [t] ∧ s.pool c = false) ∨ ∃ k, P.act l = .waitAny ts k) ∧ ts.find? s.has = none ∧
        s1 = s.setThread i { frames := .runs c l :: fs, worker := w, waits := some ts })) := by
  obtain ⟨loc, gg⟩ := g.good
  unfold Line.step at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨h, hi, e⟩ := e
  have ok := gg.thread i h hi
  cases hw : h.waits with
  | some ts =>
    left
    simp only [hw, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at e
    split at e
    · cases e
    · split at e
      · split at e
        · cases e; exact Frees.goes _
        · cases e; exact Frees.goes _
        · cases e
      · cases e
  | none =>
    have ww := ok.waits; unfold WaitsOk at ww; rw [hw] at ww
    split at e
    · cases e; left; intro x hx; simp only [setThread, upd, ↓reduceIte] at hx; cases hx; exact ⟨hw, ww.2.1⟩
    · next hr0 =>
      have hr : h.ready = true := by cases h1 : h.ready with | true => rfl | false => simp [h1, hw] at hr0
      simp only [hw] at e
      cases hf : h.frames with
      | nil => rw [hf] at e; cases e
      | cons f fs =>
        simp only [hf] at e
        have st := ok.stack; rw [hf] at st
        cases f with
        | hands q => exact .inl (Frees.end_ (fun h => by cases h) e)
        | looked t t1 l =>
          left
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · exact Frees.end_ (fun h => by cases h) e
          · cases e; exact Frees.goes _
        | starts t =>
          left
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · exact Frees.end_ (fun h => by cases h) e
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨a, ha, e⟩ := e
            cases e; exact Frees.goes _
        | adds t t1 =>
          left
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨y, hy, e⟩ := e
          split at e
          · cases e; exact (Frees.goes (s := s.setTask t1 _) fs).same rfl
          · split at e
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨a, ha, e⟩ := e
              cases e; exact Frees.goes _
            · cases e; exact Frees.goesAs _ _
        | runs c l =>
          have its : ∀ t, c = some t → (s.tasks t).isSome = true := fun t e => by
            obtain ⟨x, hx, _⟩ := gg.task t _ (gg.runs_there hi (by rw [hf, e]; exact List.mem_cons_self ..)); rw [hx]; rfl
          have hh := plain_thread hw ww hr
          rw [hf] at hh
          have at_ : s.At i c l fs h.worker := hi.trans (congrArg some hh)
          simp only at e
          cases a : P.act l <;> simp only [a] at e
          case mem f =>
            simp only [Option.bind_eq_some_iff] at e
            obtain ⟨⟨m, l'⟩, _, e⟩ := e
            cases e; exact .inl (Frees.goes _)
          case spawn kind code k =>
            left
            split at e
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨a, ha, e⟩ := e
              cases e; exact Frees.goes _
            · cases e; exact Frees.goes _
          case dep t1 kind code k =>
            left
            simp only [Option.bind_eq_some_iff] at e
            obtain ⟨x, hx, e⟩ := e
            split at e
            · cases e; exact Frees.goes _
            · split at e
              · simp only [Option.bind_eq_some_iff] at e
                obtain ⟨a, ha, e⟩ := e
                cases e; exact Frees.goes _
              · cases e; exact Frees.goes _
          case promise k => cases e; exact .inl (Frees.goes _)
          case resolve t v k =>
            left
            split at e
            · cases e
            · next hp =>
              split at e
              · cases e; exact Frees.goes _
              · exact Frees.end_ (fun _ => by cases h : s.tasks t with | none => simp [h] at hp | some _ => rfl) e
          case peek t k => cases e; exact .inl (Frees.goes _)
          case wait t k =>
            split at e
            · cases e; exact .inl (Frees.goes _)
            · next hv =>
              refine .inr ⟨c, l, fs, h.worker, at_, ?_⟩
              split at e
              · next hp =>
                simp only [Bool.not_eq_true'] at hp
                cases e
                refine .inr ⟨[t], .inl ⟨t, k, a, rfl, hp⟩, ?_, ?_⟩
                · simp only [List.find?_cons, List.find?_nil]
                  have : s.has t = false := by unfold LSt.has; cases hx : s.tasks t with | none => rfl | some x => rw [hx] at hv; simp only [Option.bind_some] at hv; simp [hv]
                  rw [this]
                · rw [hh]
              · cases e
                refine .inl ⟨{ h with waits := some [t], lends := true, told := false }, ?_, rfl⟩
                simp only [setThread, upd, ↓reduceIte]; rw [hf]
          case waitAny ts k =>
            split at e
            · cases e; exact .inl (Frees.goes _)
            · next hv =>
              cases e
              exact .inr ⟨c, l, fs, h.worker, at_, .inr ⟨ts, .inr ⟨k, a⟩, hv, by rw [hh]⟩⟩
          case phase t k =>
            left
            split at e
            · cases e; exact Frees.goes _
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨x, _, e⟩ := e
              split at e
              · cases e; exact Frees.goes _
              · simp only [Option.bind_eq_some_iff] at e
                obtain ⟨x2, _, e⟩ := e
                cases e; exact (Frees.goes _).gives
          case cancel t k =>
            left
            simp only [Option.bind_eq_some_iff] at e
            obtain ⟨x, hx, e⟩ := e
            split at e
            · cases e; exact Frees.goes _
            · cases e; exact Frees.goes _
          case canceled k => cases e; exact .inl (Frees.goes _)
          case drop t k =>
            left
            simp only [Option.bind_eq_some_iff] at e
            obtain ⟨x, hx, e⟩ := e
            split at e
            · cases e; exact Frees.goes _
            · split at e
              · cases e; exact Frees.goes _
              · simp only [Option.bind_eq_some_iff] at e
                obtain ⟨x2, hx2, e⟩ := e
                cases e; exact (Frees.goes _).gives
          case ret v =>
            left
            split at e
            · cases e; exact Frees.goes _
            · next t => exact Frees.end_ (fun _ => its t rfl) e
          case retTask t1 =>
            left
            split at e
            · cases e
            · next t _ _ => exact Frees.end_ (fun _ => its t rfl) e
            · cases e; exact Frees.goes _
          case shut k => cases e; exact .inl ((Frees.goes _).starts).gives
          case join k =>
            split at e
            · cases e; exact .inl (Frees.goes _).gives
            · cases e

end Tasks.LSt

#print axioms Tasks.LSt.step_own
