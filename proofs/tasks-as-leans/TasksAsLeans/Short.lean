import TasksAsLeans.Lend

/-! # Shorter kinds of steps -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

/-! ## The code of a `bind` gives a task without a value -/

theorem gives_task_done (g : s.Inv P) {t : Tid} (h : s.At i (some t) l fs w) {t1 : Tid} (a : P.act l = .retTask t1) (no : (s.tasks t1).bind (·.val) = none) :
    Done P i s (s.goes i (.looked t t1 l :: fs)) := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ h
  have e1 : s.goes i (.looked t t1 l :: fs) = s.with1 i { frames := .looked t t1 l :: fs, worker := w } := by
    have h' : s.threads i = _ := h
    rw [with1_is]; simp only [LSt.goes, goesAs, isWorker, h', setThread]; congr 1
  rw [e1]
  refine with1_done g h rfl rfl rfl rfl ⟨by simp, ok.stack, ok.calm, ok.begun, ok.worker, ⟨rfl, rfl, rfl⟩, ok.plain⟩ fun loc' g' hl => ?_
  have hl' : s.locked.At i (some t) l fs w := hl
  have hn : ((s.locked.raw P).tasks t1).bind (·.val) = none := ((locked_keeps s).val t1).trans no
  simp only [Official.moves, Official.step, raw_at hl', Option.bind_eq_bind, Option.bind_some, a, hn]
  simp only [State.goes, raw_at hl', List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
  have th : s.locked.thread P { frames := .looked t t1 l :: fs, worker := w } = some { frames := .looked t t1 l :: fs.filterMap LFr.abs, worker := w } := by simp [LSt.thread, LFr.abs]
  rw [th]; rfl

/-! ## The main thread is over -/

theorem over_done (g : s.Inv P) (h : s.At i none l fs w) {v : V} (a : P.act l = .ret v) : Done P i s (s.goes i fs) ∧ i = 0 ∧ fs = [] := by
  obtain ⟨loc0, g0⟩ := g.good
  have ok0 := g0.thread i _ h
  obtain ⟨rfl, rfl⟩ : fs = [] ∧ i = 0 := ok0.stack
  refine ⟨?_, rfl, rfl⟩
  have wf : w = false := ok0.worker
  subst wf
  have e1 : s.goes 0 [] = s.then_ (fun _ x => x) 0 none 0 0 := by
    simp only [LSt.goes, goesAs, List.isEmpty_nil, ↓reduceIte, then_, tr, id, List.append_nil, Nat.add_zero]
    congr 1
  rw [e1]
  have hid : s.Hides (fun _ x => x) 0 none [] 0 0 := ⟨⟨_, h, by simp, by simp, by simp⟩, fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩
  have hl : s.locked.At 0 none l [] false := locked_thread g0 h
  refine Hides.done g (fun loc _ => hid) (fun loc gg => ⟨loc, ?_⟩) fun loc g' nx => ?_
  · have at' : ∀ pl, (s.then_ (fun _ x => x) 0 none 0 0).at_ [] pl = s.at_ [] pl := fun pl => by
      rw [then_at]
      cases pl with
      | left j => dsimp only; split
                  · next e => subst e; simp only [at_, show s.threads 0 = _ from h]; rfl
                  · rfl
      | runs j => dsimp only; split
                  · next e => subst e; simp only [at_, show s.threads 0 = _ from h]; rfl
                  · rfl
      | _ => rfl
    refine gg.then_ h (fun _ => False) none ⟨fun pl t => by rw [at']; exact gg.mem pl t, fun pl => by rw [at']; exact gg.nodup pl⟩ (same_later _) (fun _ e => by cases e)
      (fun d _ => ⟨rfl, rfl, fun y _ => ⟨y, rfl, rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩) (fun _ e => e.elim) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => by cases hy) ?_
    rw [(hid.sees gg).withTask]; exact gg.made
  · rw [raw_at1 _ fun j y n hj => rfl]
    simp only [Official.moves, Official.step, raw_at hl, Option.bind_eq_bind, Option.bind_some, a]
    simp only [State.goes, List.filterMap_nil, List.isEmpty_nil, ↓reduceIte]
    rfl

/-! ## The process ends: everything that's queued may run now -/

theorem shut_done (g : s.Inv P) (h : s.At i c l fs w) {k : L} (a : P.act l = .shut k) :
    Done P i s ((({ s.locked with shut := true } : LSt M L V).goes i (.runs c k :: fs)).starts).gives := by
  have st := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := g
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  have line := locked_line s
  have hl : s.locked.At i c l fs w := locked_thread gg h
  -- it goes on, and then nothing holds the queue back
  have i1 : s.locked.Inv P := ⟨⟨loc', g'⟩, fun _ => st⟩
  obtain ⟨⟨loc1, g1⟩, _⟩ := i1.goes' k hl
  let W : LSt M L V := ({ s.locked with shut := true } : LSt M L V).goes i (.runs c k :: fs)
  have gW : W.GoodAt P [] loc1 := ⟨g1.mem, g1.nodup, g1.task, g1.own, g1.over, g1.promise, g1.dead, g1.nowhere, g1.there, g1.threads, g1.thread, g1.made⟩
  have lW : W.line = [] := line
  have hlS : ({ s.locked with shut := true } : LSt M L V).At i c l fs w := hl
  have mv : Official.moves P (s.locked.raw P) (.thread i) = some (W.raw P) := by
    have l0 : (s.locked.raw P).lock = none := rfl
    simp only [Official.moves, Official.step, raw_at hl, Option.bind_eq_bind, Option.bind_some, a, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (raw_goes (P := P) hlS k).symm
  have es : W.starts = starts.go W.queued W := rfl
  show Done P i s W.starts.gives
  rw [es]
  obtain ⟨loc2, g2⟩ := gW.starts W.queued
  have l2 : (starts.go W.queued W).line = [] := (starts_go_line _ _).trans lW
  have s2 : (starts.go W.queued W).Settled := starts_leaves _ (Nat.le_refl _) gW.toQueue
  refine ⟨?_, ⟨⟨loc2, g2.gives⟩, fun _ => by rw [gives_is g2]; exact givesTo_settled s2 _⟩, fun j n => .inr fun e => ?_⟩
  rotate_left
  · show (((starts.go W.queued W).threads j).map _).isSome = true
    rw [Option.isSome_map]
    refine starts_stay _ W ?_
    show (upd s.locked.threads i _ j).isSome = true
    simp only [upd, n, ↓reduceIte]; exact e
  rw [abs_raw P s, abs_empty (S := (starts.go W.queued W).gives) l2]
  refine By.trans (.one mv (.inr (st.quiet g'.toShape line)) (g'.calm i (by rw [show s.locked.threads i = _ from hl]; rfl))) ?_
  exact ((drain _ _ (Nat.le_refl _) gW.toShape gW.toQueue lW 0).1 (Nat.zero_le _)).trans (gives_followed g2 l2 s2)

/-- And it waits until nothing runs or is queued. -/
theorem join_done (g : s.Inv P) (h : s.At i c l fs w) {k : L} (a : P.act l = .join k)
    (e : (decide (s.locked.made = 0) && decide (s.locked.back = 0) && (List.range (s.locked.nextTask + 1)).all fun j => j == i || (s.locked.threads j).isNone) = true) :
    Done P i s (s.locked.goes i (.runs c k :: fs)).gives := by
  obtain ⟨loc, gg⟩ := g.good
  have hl : s.locked.At i c l fs w := locked_thread gg h
  refine own_goes g h _ ?_
  rw [raw_goes hl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  have f1 : (s.locked.raw P).allLeft = true := by
    unfold State.allLeft
    rw [show (s.locked.raw P).starting = 0 from rfl, show (s.locked.raw P).made = 0 from e1]; rfl
  have f2 : (s.locked.raw P).back = 0 := e2
  have f3 : (List.range ((s.locked.raw P).nextTask + 1)).all (fun j => j == i || ((s.locked.raw P).threads j).isNone) = true := by
    rw [List.all_eq_true]
    intro j hj
    rcases e3 j hj with q | q
    · rw [q]; rfl
    · have : (s.locked.raw P).threads j = none := by show (s.locked.threads j).bind _ = none; rw [q]; rfl
      rw [this]; simp
  have l0 : (s.locked.raw P).lock = none := rfl
  simp only [Official.moves, Official.step, raw_at hl, Option.bind_eq_bind, Option.bind_some, a, l0, f1, f2, f3, Option.isNone_none, decide_true, Bool.and_self, ↓reduceIte]
  rfl

end Tasks.LSt

#print axioms Tasks.LSt.gives_task_done
#print axioms Tasks.LSt.over_done
#print axioms Tasks.LSt.shut_done
#print axioms Tasks.LSt.join_done
