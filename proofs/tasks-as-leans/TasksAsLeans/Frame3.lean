import TasksAsLeans.Frame2

/-! # What a step of slean's leaves alone: every step -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 s2 : LSt M L V} {i j : Thr} {loc : Tid → Option Place}

theorem Frame2.new_ {x : Task L V} (h : s.tasks s.nextTask = none) : Frame2 j s (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask x) :=
  (Frame2.same' rfl rfl : Frame2 j s ({ s with nextTask := s.nextTask + 1 } : LSt M L V)).trans (Frame2.setTask fun y hy => by
    rw [show ({ s with nextTask := s.nextTask + 1 } : LSt M L V).tasks = s.tasks from rfl, h] at hy; cases hy)

theorem Frame2.lined (es : List Entry) : Frame2 j s ({ s with line := es } : LSt M L V) := Frame2.same' rfl rfl

theorem Frame2.end_ (n : i ≠ j) {fs : List (LFr L)} {t : Tid} {v : Option V} (ht : v.isSome = true → (s.tasks t).isSome = true) (h : Line.end_ s i fs t v = some s1) : Frame2 j s s1 := by
  cases v with
  | none => rw [end_none] at h; exact Frame2.handsOn n (fun _ x _ => ⟨x, rfl, rfl⟩) h
  | some v =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ht rfl)
    rw [end_some hx] at h
    refine Frame2.handsOn n (fun u y hy => ?_) h
    by_cases q : u = t
    · subst q; rw [hx] at hy; cases hy
      obtain ⟨z, a1, a2, _⟩ := endTasks_own (t := u) (x := x) v (some x); exact ⟨z, a1, a2⟩
    · obtain ⟨z, a1, a2, _⟩ := endTasks_other (x := x) v q y; exact ⟨z, a1, a2⟩

theorem step_frame (gi : s.Inv P) (n : i ≠ j) (e : Line.step P s i = some s1) : Frame2 j s s1 := by
  obtain ⟨loc, g⟩ := gi.good
  obtain ⟨loc2, g2⟩ := g.go s.line rfl
  have g2 : s.locked.GoodAt P [] loc2 := g2
  have lk : Frame2 j s s.locked := Frame2.locked g
  have fresh := (g.unused (Nat.le_refl s.nextTask)).2.1
  unfold Line.step at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨h, hi, e⟩ := e
  have ok := g.thread i h hi
  cases hw : h.waits with
  | some ts =>
        simp only [hw, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at e
        split at e
        · cases e
        · split at e
          · split at e
            · cases e; exact Frame2.goes n _
            · cases e; exact Frame2.goes n _
            · cases e
          · cases e
  | none =>
   split at e
   · cases e; exact Frame2.setThread n _
   · next hr0 =>
    have hr : h.ready = true := by cases h1 : h.ready with | true => rfl | false => simp [h1, hw] at hr0
    simp only [hw] at e
    cases hf : h.frames with
    | nil => rw [hf] at e; cases e
    | cons f fs =>
      simp only [hf] at e
      have st := ok.stack; rw [hf] at st
      cases f with
      | hands q => exact Frame2.end_ n (fun h => by cases h) e
      | looked t t1 l =>
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨x, hx, e⟩ := e
        split at e
        · exact Frame2.end_ n (fun h => by cases h) e
        · cases e; exact (Frame2.setTask fun y hy => by rw [hx] at hy; cases hy; rfl).trans (Frame2.goes n _)
      | starts t =>
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨x, hx, e⟩ := e
        split at e
        · exact Frame2.end_ n (fun h => by cases h) e
        · simp only [Option.bind_eq_some_iff] at e
          obtain ⟨a, ha, e⟩ := e
          cases e; exact (Frame2.begins ha).trans (Frame2.goes n _)
      | adds t t1 =>
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨y, hy, e⟩ := e
        split at e
        · cases e
          exact ((Frame2.setTask (t := t1) (y := { y with deps := t :: y.deps }) fun z hz => by rw [hy] at hz; cases hz; rfl).trans (Frame2.goes n fs)).trans (Frame2.same' rfl rfl)
        · split at e
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨a, ha, e⟩ := e
            cases e; exact (Frame2.begins ha).trans (Frame2.goes n _)
          · cases e; exact (Frame2.lined _).trans (Frame2.goesAs n _ _)
      | runs c l =>
        have its : ∀ t, c = some t → (s.tasks t).isSome = true := fun t e => by
          obtain ⟨x, hx, _⟩ := g.task t _ (g.runs_there hi (by rw [hf, e]; exact List.mem_cons_self ..)); rw [hx]; rfl
        simp only at e
        cases a : P.act l <;> simp only [a] at e
        case mem f =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨⟨m, l'⟩, _, e⟩ := e
          cases e; exact (Frame2.same' rfl rfl : Frame2 j s ({ s with mem := m } : LSt M L V)).trans (Frame2.goes n _)
        case spawn kind code k =>
          split at e
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨a, ha, e⟩ := e
            cases e; exact ((Frame2.new_ fresh).trans (Frame2.begins ha)).trans (Frame2.goes n _)
          · cases e; exact ((Frame2.new_ fresh).trans (Frame2.lined _)).trans (Frame2.goes n _)
        case dep t1 kind code k =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · cases e
            refine ((Frame2.new_ fresh).trans (Frame2.setTask fun y hy => ?_)).trans (Frame2.goes n _)
            have ne : t1 ≠ s.nextTask := fun e => by rw [e, fresh] at hx; cases hx
            simp only [LSt.setTask, upd, ne, ↓reduceIte] at hy
            rw [hx] at hy; cases hy; rfl
          · split at e
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨a, ha, e⟩ := e
              cases e; exact ((Frame2.new_ fresh).trans (Frame2.begins ha)).trans (Frame2.goes n _)
            · cases e; exact ((Frame2.new_ fresh).trans (Frame2.lined _)).trans (Frame2.goes n _)
        case promise k => cases e; exact (Frame2.new_ fresh).trans (Frame2.goes n _)
        case resolve t v k =>
          split at e
          · cases e
          · next hp =>
            split at e
            · cases e; exact Frame2.goes n _
            · exact Frame2.end_ n (fun _ => by cases h : s.tasks t with | none => simp [h] at hp | some _ => rfl) e
        case peek t k => cases e; exact Frame2.goes n _
        case wait t k =>
          split at e
          · cases e; exact Frame2.goes n _
          · split at e
            · cases e; exact Frame2.setThread n _
            · cases e; exact (Frame2.lined _).trans (Frame2.setThread n _)
        case waitAny ts k =>
          split at e
          · cases e; exact Frame2.goes n _
          · cases e; exact Frame2.setThread n _
        case phase t k =>
          split at e
          · cases e; exact Frame2.goes n _
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨x, _, e⟩ := e
            split at e
            · cases e; exact Frame2.goes n _
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨x2, _, e⟩ := e
              cases e; exact (lk.trans (Frame2.goes n _)).trans Frame2.gives
        case cancel t k =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · cases e; exact Frame2.goes n _
          · cases e; exact (Frame2.setTask fun y hy => by rw [hx] at hy; cases hy; rfl).trans (Frame2.goes n _)
        case canceled k => cases e; exact Frame2.goes n _
        case drop t k =>
          have dies : ∀ {S : LSt M L V} {x : Task L V}, S.tasks t = some x → Frame2 j S (({ S.setTask t { x with dead := true, canceled := true, code := none, deps := [] } with
              tasks := fun d => ((S.setTask t { x with dead := true, canceled := true, code := none, deps := [] }).tasks d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y } : LSt M L V).goes i (.runs c k :: fs)) := fun {S x} hx => by
            let S1 : LSt M L V := S.setTask t { x with dead := true, canceled := true, code := none, deps := [] }
            let S2 : LSt M L V := { S1 with tasks := fun d => (S1.tasks d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y }
            have h1 : Frame2 j S S1 := Frame2.setTask fun y hy => by rw [hx] at hy; cases hy; rfl
            have h2 : Frame2 j S1 S2 := Frame2.same rfl fun d y hy => by
              show ∃ x', (S1.tasks d).map _ = some x' ∧ _
              rw [hy, Option.map_some]; split <;> exact ⟨_, rfl, rfl⟩
            exact (h1.trans h2).trans (Frame2.goes n _)
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · cases e; exact Frame2.goes n _
          · split at e
            · cases e; exact dies hx
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨x2, hx2, e⟩ := e
              cases e; exact (lk.trans (dies hx2)).trans Frame2.gives
        case ret v =>
          split at e
          · cases e; exact Frame2.goes n _
          · next t => exact Frame2.end_ n (fun _ => its t rfl) e
        case retTask t1 =>
          split at e
          · cases e
          · next t _ _ => exact Frame2.end_ n (fun _ => its t rfl) e
          · cases e; exact Frame2.goes n _
        case shut k =>
          cases e
          -- it goes on, and then what's queued starts
          have hi2 := locked_thread g hi
          have ww := ok.waits; unfold WaitsOk at ww; rw [hw] at ww
          have hh := plain_thread hw ww hr
          have hl : s.locked.At i c l fs h.worker := by unfold At; rw [hi2, hh, hf]
          have i1 : s.locked.Inv P := ⟨⟨loc2, g2⟩, fun _ => gi.locked⟩
          obtain ⟨⟨loc1, g1⟩, _⟩ := i1.goes' k hl
          let W : LSt M L V := ({ s.locked with shut := true } : LSt M L V).goes i (.runs c k :: fs)
          have gW : W.GoodAt P [] loc1 := ⟨g1.mem, g1.nodup, g1.task, g1.own, g1.over, g1.promise, g1.dead, g1.nowhere, g1.there, g1.threads, g1.thread, g1.made⟩
          have fW : Frame2 j s.locked W := (Frame2.same' rfl rfl : Frame2 j s.locked ({ s.locked with shut := true } : LSt M L V)).trans (Frame2.goes n _)
          exact ((lk.trans fW).trans (Frame2.starts gW)).trans Frame2.gives
        case join k =>
          split at e
          · cases e; exact (lk.trans (Frame2.goes n _)).trans Frame2.gives
          · cases e

/-- **What a step of `w`'s leaves alone in a thread that isn't `w`.** -/
theorem moves_frame (g : s.Inv P) {w : Line.Who} (n : w ≠ .thread j) (e : Line.moves P s w = some s1) : Frame2 j s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have lk : Frame2 j s s.locked := Frame2.locked gg
  cases w with
  | thread i => exact step_frame g (fun e => n (by rw [e])) e
  | back =>
    simp only [Line.moves] at e
    unfold Line.returns at e
    split at e
    · cases e; exact Frame2.same' rfl rfl
    · cases e
  | line =>
    simp only [Line.moves] at e
    unfold Line.works at e
    cases hl : s.line with
    | nil => rw [hl] at e; cases e
    | cons x es => rw [hl] at e; cases e; exact Frame2.works1 gg hl
  | gives =>
    simp only [Line.moves] at e
    unfold Line.ends at e
    split at e
    · cases e; exact Frame2.gives.trans (Frame2.same' rfl rfl)
    · cases e

end Tasks.LSt

#print axioms Tasks.LSt.step_frame
#print axioms Tasks.LSt.moves_frame
