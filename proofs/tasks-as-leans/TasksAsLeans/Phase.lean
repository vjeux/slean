import TasksAsLeans.Gives

/-! # `IO.getTaskState` of a task without a value, the line worked off, and a place that's taken back -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

/-- To work off one entry is no step of official Lean's. -/
theorem works_stays (g : s.Inv P) {e : Entry} {es : List Entry} (h : s.line = e :: es) : Stays P s (({ s with line := es } : LSt M L V).works1 e) := by
  refine ⟨works1_abs P h, ?_⟩
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨_, gt, ns⟩ := gg.takes h
  rw [List.append_nil] at gt
  exact ⟨gg.works1 h, fun _ => GoodAt.works1_settled e gt ns⟩

/-- One who has waited has his place back, whatever is in the line by then: a step of official Lean's thread. -/
theorem ends_followed (g : s.Inv P) {h : LTh L} (hi : s.threads i = some h) (ht : h.told = true) (hl : h.lends = true) : Follows P (s.abs P) ((s.comeBack i h).abs P) ∧ (s.comeBack i h).Inv P := by
  have st := g.locked
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  refine ⟨?_, ⟨⟨loc, ?_⟩, fun e => ?_⟩⟩
  · rw [abs_raw, abs_raw, comeBack_locked gg st hi hl]
    exact g'.gives_followed (locked_line s) st (locked_thread gg hi) ht hl
  · -- what's put behind the line has no task
    have k := gg.gives hi ht
    have fr : (s.line ++ [({ free := [], settle := false, places := 1 } : Entry)]).flatMap (·.free) = s.line.flatMap (·.free) := by simp
    refine ⟨fun pl t => ?_, fun pl => ?_, k.task, k.own, k.over, k.promise, k.dead, k.nowhere, k.there, k.threads, k.thread, ?_⟩
    · cases pl with
      | line => show t ∈ (s.line ++ _).flatMap _ ↔ _; rw [fr]; exact k.mem .line t
      | queue p => exact k.mem (.queue p) t
      | dep u => exact k.mem (.dep u) t
      | left j => exact k.mem (.left j) t
      | runs j => exact k.mem (.runs j) t
      | limbo => exact k.mem .limbo t
    · cases pl with
      | line => show ((s.line ++ _).flatMap _).Nodup; rw [fr]; exact k.nodup .line
      | queue p => exact k.nodup (.queue p)
      | dep u => exact k.nodup (.dep u)
      | left j => exact k.nodup (.left j)
      | runs j => exact k.nodup (.runs j)
      | limbo => exact k.nodup .limbo
    · have w : (s.comeBack i h).withTask = (s.gives i h).withTask := by
        unfold LSt.withTask LSt.coming
        show (s.gives i h).count (·.worker) + s.back + ((s.line ++ _).filter _).length = _
        rw [List.filter_append, List.length_append]; rfl
      rw [w]; exact k.made
  · have : s.line ++ [_] = [] := e
    simp at this

/-- The thread `i` goes on in its own code, in the state with the line worked off. -/
theorem own_goes (g : s.Inv P) (h : s.At i c l fs w) (l' : L) (step : Official.moves P (s.locked.raw P) (.thread i) =
    some ((s.locked.goes i (.runs c l' :: fs)).raw P)) : Done P i s (s.locked.goes i (.runs c l' :: fs)) := by
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  have hl : s.locked.At i c l fs w := locked_thread gg h
  have i1 : s.locked.Inv P := ⟨⟨loc', g'⟩, fun _ => g.locked⟩
  obtain ⟨⟨loc1, g1⟩, st⟩ := i1.goes' l' hl
  have ln : (s.locked.goes i (.runs c l' :: fs)).line = [] := locked_line s
  exact g.lockedDone (by rw [show s.threads i = _ from h]; rfl) step g1 ln (st ln) fun j n e => by
    show (upd s.locked.threads i _ j).isSome = true
    simp only [upd, n, ↓reduceIte]; exact e

/-- What official Lean's state is where a thread goes on in its own code. -/
theorem raw_goes (h : S.At i c l fs w) (l' : L) : (S.goes i (.runs c l' :: fs)).raw P = (S.raw P).goes i (.runs c l' :: fs.filterMap LFr.abs) := by
  have h' : S.threads i = _ := h
  simp only [LSt.goes, goesAs, isWorker, h', raw, State.goes, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
  congr 1; funext j
  simp only [upd]; split
  · next e =>
    simp [LSt.thread, LFr.abs]
  · rfl

theorem phase_running_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : Phase → L} {x : Task L V} (a : P.act l = .phase t k) (hx : s.tasks t = some x)
    (hv : x.val = none) (hc : x.code = none) : Done P i s (s.goes i (.runs c (k .running) :: fs)) := by
  refine g.one (by rw [show s.threads i = _ from h]; rfl) ?_ (g.goes' _ h) (g.passes' h _)
  rw [goes_abs' P (g.fresh h) h]
  have tx : (s.abs P).tasks t = some x := locked_begun s hx hc
  have l0 : (s.abs P).lock = none := rfl
  simp only [Official.moves, Official.step, abs_at P (g.fresh h) h, Option.bind_eq_bind, Option.bind_some, a, tx, hv, hc, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem phase_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : Phase → L} {x : Task L V} (a : P.act l = .phase t k) (hx : s.locked.tasks t = some x)
    (hv : x.val = none) : Done P i s (s.locked.goes i (.runs c (k (if x.code.isSome then .waiting else .running)) :: fs)) := by
  obtain ⟨loc, gg⟩ := g.good
  have hl : s.locked.At i c l fs w := locked_thread gg h
  refine own_goes g h _ ?_
  rw [raw_goes hl]
  have tx : (s.locked.raw P).tasks t = some x := hx
  have l0 : (s.locked.raw P).lock = none := rfl
  simp only [Official.moves, Official.step, raw_at hl, Option.bind_eq_bind, Option.bind_some, a, tx, hv, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rfl

end Tasks.LSt

#print axioms Tasks.LSt.works_stays
#print axioms Tasks.LSt.ends_followed
#print axioms Tasks.LSt.phase_running_done
#print axioms Tasks.LSt.phase_done
