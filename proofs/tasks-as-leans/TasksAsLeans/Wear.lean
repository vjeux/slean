import TasksAsLeans.Steps1

/-!
# The mark `asked` is for the proof alone

`wear A` marks the threads that `A` names. slean's steps do the same with the marks as without them (`moves_wear`): they never read it.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 : LSt M L V} {i : Thr} {A : Thr → Bool} {loc : Tid → Option Place} {h0 : LTh L}

def wearTh (A : Thr → Bool) (j : Thr) (h : Option (LTh L)) : Option (LTh L) := h.map fun h => { h with asked := A j }
def wear (A : Thr → Bool) (s : LSt M L V) : LSt M L V := { s with threads := fun j => wearTh A j (s.threads j) }

theorem wear_tr (s : LSt M L V) : s.wear A = s.tr (fun _ x => x) (wearTh A) id [] 0 0 := by
  simp only [wear, tr, id, List.append_nil, Nat.add_zero]

theorem wearTh_any (p : LTh L → Bool) (hp : ∀ h b, p { h with asked := b } = p h) (j : Thr) (h : Option (LTh L)) : (wearTh A j h).any p = h.any p := by
  unfold wearTh; cases h <;> simp [hp]

/-- `A` names nobody whose thread is new. -/
theorem wear_locked (g : s.GoodAt P [] loc) (hA : ∀ t, s.threads (t + 1) = none → A (t + 1) = false) : (s.wear A).locked = s.locked.wear A := by
  rw [wear_tr, wear_tr]
  refine locked_tr (A := s.Has) ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun t a l w b => ?_, fun t a => ?_⟩ id_plain ?_ fun e he t ht => .inr ⟨e, he, ht⟩
  · simp [wearTh, hA t (g.has_thread a).1]
  · simp [wearTh, hA t (g.has_thread a).1]
  · refine ⟨fun p t ht => .inl ⟨p, ht⟩, fun _ _ _ _ _ _ _ => rfl, ?_, ?_, ?_, fun t a => by rw [(g.has_thread a).1]; rfl, fun t a => (g.has_thread a).2⟩
    · unfold LSt.count tr; simp only [wearTh_any (fun h => h.lends) fun _ _ => rfl]; rfl
    · unfold LSt.withTask LSt.count LSt.coming tr; simp only [wearTh_any (fun h => h.worker) fun _ _ => rfl, List.append_nil, Nat.add_zero]
    · unfold LSt.busy LSt.count LSt.coming LSt.leaving tr; simp only [wearTh_any (fun h => h.worker && !h.lends) fun _ _ => rfl, List.append_nil, Nat.add_zero, List.map_nil, List.sum_nil]

/-! ## Each piece of a step -/

theorem wear_goesAs (ha : A i = false) (gs : List (LFr L)) (w : Bool) : (s.wear A).goesAs i gs w = (s.goesAs i gs w).wear A := by
  simp only [goesAs, wear]; congr 1; funext j
  simp only [upd]; split
  · next e => subst e; split <;> simp [wearTh, ha]
  · rfl
theorem wear_isWorker : (s.wear A).isWorker i = s.isWorker i := wearTh_any (fun h => h.worker) (fun _ _ => rfl) i _
theorem wear_goes (ha : A i = false) (gs : List (LFr L)) : (s.wear A).goes i gs = (s.goes i gs).wear A := by unfold goes; rw [wear_isWorker, wear_goesAs ha]
theorem wear_setThread (ha : A i = false) (h : LTh L) (hq : h.asked = false) : (s.wear A).setThread i h = (s.setThread i h).wear A := by
  simp only [setThread, wear]; congr 1; funext j
  simp only [upd]; split
  · next e => subst e; simp only [wearTh, Option.map_some, ha]; rw [← hq]
  · rfl
theorem wear_tells (d : Bool) : (s.wear A).tells d = (s.tells d).wear A := by
  unfold LSt.tells; split
  · simp only [wear]; congr 1; funext j
    show (wearTh A j (s.threads j)).map _ = wearTh A j ((s.threads j).map _)
    unfold wearTh; cases s.threads j with
    | none => rfl
    | some h => simp only [Option.map_some, show (({ s with threads := fun j => (s.threads j).map fun h => { h with asked := A j } } : LSt M L V).has) = s.has from rfl]; split <;> rfl
  · rfl
theorem wear_tellsEarly (d : Bool) : (s.wear A).tellsEarly d = (s.tellsEarly d).wear A := by
  unfold LSt.tellsEarly; split
  · simp only [wear]; congr 1; funext j
    show (wearTh A j (s.threads j)).map _ = wearTh A j ((s.threads j).map _)
    unfold wearTh; cases s.threads j with
    | none => rfl
    | some h => simp only [Option.map_some, show (({ s with threads := fun j => (s.threads j).map fun h => { h with asked := A j } } : LSt M L V).has) = s.has from rfl]; split <;> rfl
  · rfl
theorem wear_gives : (s.wear A).gives = s.gives.wear A := by
  unfold LSt.gives; simp only [wear]; congr 1; funext j
  unfold wearTh; cases s.threads j with
  | none => rfl
  | some h => simp only [Option.map_some]; split <;> rfl
theorem wear_begins {t : Tid} : (s.wear A).begins t = (s.begins t).map fun (s, l) => (s.wear A, l) := by
  unfold LSt.begins
  rw [show (s.wear A).tasks = s.tasks from rfl]
  cases hx : s.tasks t with
  | none => rfl
  | some x => cases h : x.code with
    | none => simp [h]
    | some c => simp only [Option.bind_eq_bind, Option.bind_some, h]; rfl

/-- The thread `i` as `A` marks it, where `A` doesn't name it. -/
theorem wear_at (ha : A i = false) (hi : s.threads i = some h0) (hq : h0.asked = false) : (s.wear A).threads i = some h0 := by
  show wearTh A i (s.threads i) = _
  rw [hi]; simp only [wearTh, Option.map_some, ha, Option.some.injEq]; rw [← hq]

/-- What's handed on. -/
theorem handsOn_wear (ha : A i = false) (φ : Tid → Option (Task L V) → Option (Task L V)) (fs : List (LFr L)) : (s.wear A).handsOn φ i fs = (s.handsOn φ i fs).map (wear A) := by
  unfold handsOn
  have h1 : Line.upTo (s.wear A) (Line.left fs).1 = Line.upTo s (Line.left fs).1 := by
    have : ∀ ls, Line.upTo (s.wear A) ls = Line.upTo s ls := fun ls => by
      induction ls with
      | nil => rfl
      | cons l ls ih => unfold Line.upTo; rw [ih]; rfl
    exact this _
  have h2 : Line.through1 (s.wear A) (Line.left fs).1 = Line.through1 s (Line.left fs).1 := by cases (Line.left fs).1 <;> rfl
  rw [h1, h2]
  rcases Line.upTo s (Line.left fs).1 with ⟨now, _ | ⟨t, rest⟩⟩
  · simp only [Option.map_some, Option.some.injEq, wear_isWorker]
    rw [← wear_tells]
    exact congrArg (fun Y : LSt M L V => Y.tells _) (wear_goesAs (s := ({ s with tasks := fun d => φ d (s.tasks d), line := s.line ++ endEntry now ((Line.left fs).2.isEmpty && s.isWorker i) } : LSt M L V)) ha _ _)
  · dsimp only
    have hb := wear_begins (s := ({ s with tasks := fun d => φ d (s.tasks d) } : LSt M L V)) (A := A) (t := t)
    rw [show ({ (s.wear A) with tasks := fun d => φ d ((s.wear A).tasks d) } : LSt M L V) = ({ s with tasks := fun d => φ d (s.tasks d) } : LSt M L V).wear A from rfl, hb]
    cases ({ s with tasks := fun d => φ d (s.tasks d) } : LSt M L V).begins t with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      rw [← wear_tellsEarly, ← wear_tells]
      exact congrArg (fun Y : LSt M L V => (Y.tells _).tellsEarly true) (wear_goes (s := ({ a.1 with line := a.1.line ++ cutEntry now } : LSt M L V)) ha _)

theorem wear_starts (g : ∀ t, s.Has t → s.threads (t + 1) = none ∧ t < s.nextTask) (hA : ∀ t, s.threads (t + 1) = none → A (t + 1) = false) : (s.wear A).starts = s.starts.wear A := by
  unfold starts
  have q := starts_tr (φ := fun _ x => x) (ψ := wearTh A) (m := id) (ext := []) (δ := 0) (β := 0) (A := s.Has) ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun t a l w b => by simp [wearTh, hA t (g t a).1], fun t a => by simp [wearTh, hA t (g t a).1]⟩ id_plain s.queued (s := s)
    ⟨fun p t ht => .inl ⟨p, ht⟩, fun _ _ _ _ _ _ _ => rfl, by unfold LSt.count tr; simp only [wearTh_any (fun h => h.lends) fun _ _ => rfl]; rfl,
      by unfold LSt.withTask LSt.count LSt.coming tr; simp only [wearTh_any (fun h => h.worker) fun _ _ => rfl, List.append_nil, Nat.add_zero],
      by unfold LSt.busy LSt.count LSt.coming LSt.leaving tr; simp only [wearTh_any (fun h => h.worker && !h.lends) fun _ _ => rfl, List.append_nil, Nat.add_zero, List.map_nil, List.sum_nil], fun t a => by rw [(g t a).1]; rfl, fun t a => (g t a).2⟩
  rw [wear_tr, wear_tr]; exact q.1

/-- A new task that begins at once. -/
theorem wear_beginsOn (ha : A i = false) (Y : LSt M L V) (t : Tid) (gs : List (LFr L)) : (((Y.wear A).begins t).bind fun a => some (a.1.goes i (.runs (some t) a.2 :: gs))) =
    ((Y.begins t).bind fun a => some (a.1.goes i (.runs (some t) a.2 :: gs))).map (wear A) := by
  rw [wear_begins]
  cases Y.begins t with
  | none => rfl
  | some a => exact congrArg some (wear_goes ha _)

/-- **A step of a thread that isn't marked is the same with the marks and without.** -/
theorem step_wear (g : s.GoodAt P [] loc) (hA : ∀ t, s.threads (t + 1) = none → A (t + 1) = false) (ha : A i = false) (hq : ∀ h, s.threads i = some h → h.asked = false) :
    Line.step P (s.wear A) i = (Line.step P s i).map (wear A) := by
  have lk := wear_locked g hA
  have endW : ∀ fs t (v : Option V), (v.isSome = true → (s.tasks t).isSome = true) → Line.end_ (s.wear A) i fs t v = (Line.end_ s i fs t v).map (wear A) := fun fs t v h => by
    cases v with
    | none => rw [end_none, end_none]; exact handsOn_wear ha _ _
    | some v =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h rfl)
      rw [end_some hx, end_some (s := s.wear A) hx]; exact handsOn_wear ha _ _
  cases hi : s.threads i with
  | none =>
    have : (s.wear A).threads i = none := by show wearTh A i (s.threads i) = _; rw [hi]; rfl
    unfold Line.step; simp only [hi, this, Option.bind_eq_bind, Option.bind_none]; rfl
  | some h0 =>
    have hq0 := hq h0 hi
    have hi' := wear_at ha hi hq0
    have ok := g.thread i h0 hi
    unfold Line.step
    simp only [hi, hi', Option.bind_eq_bind, Option.bind_some]
    cases hw : h0.waits with
    | some ts =>
        simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · rw [show (s.wear A).has = s.has from rfl]
          cases ts.find? s.has with
          | none => rfl
          | some t => cases h0.frames with
            | nil => rfl
            | cons f fs => cases f with
              | runs c l =>
                simp only
                rw [show (s.wear A).tasks = s.tasks from rfl]
                cases P.act l <;> try rfl
                · cases (s.tasks t).bind (·.val) with
                  | none => rfl
                  | some v => exact congrArg some (wear_goes ha _)
                · exact congrArg some (wear_goes ha _)
              | _ => rfl
    | none =>
     cases hr : h0.ready with
     | false =>
      simp only [Option.isNone_none, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact congrArg some (wear_setThread ha _ hq0)
     | true =>
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hf : h0.frames with
        | nil => rfl
        | cons f fs => cases f with
          | hands q => exact endW _ _ _ (fun e => by cases e)
          | looked t t1 l =>
            simp only
            rw [show (s.wear A).tasks = s.tasks from rfl]
            cases hx : s.tasks t with
            | none => rfl
            | some x =>
              simp only [Option.bind_some]
              split
              · exact endW _ _ _ (fun e => by cases e)
              · exact congrArg some (wear_goes (s := s.setTask t _) ha _)
          | starts t =>
            simp only
            rw [show (s.wear A).tasks = s.tasks from rfl]
            cases hx : s.tasks t with
            | none => rfl
            | some x =>
              simp only [Option.bind_some]
              split
              · exact endW _ _ _ (fun e => by cases e)
              · rw [wear_begins]
                cases s.begins t with
                | none => rfl
                | some a => exact congrArg some (wear_goes ha _)
          | adds t t1 =>
            simp only
            rw [show (s.wear A).tasks = s.tasks from rfl]
            cases hy : s.tasks t1 with
            | none => rfl
            | some y =>
              simp only [Option.bind_some]
              split
              · have := wear_goes (s := s.setTask t1 { y with deps := t :: y.deps }) ha fs
                exact congrArg (fun Y : LSt M L V => some { Y with back := if (fs.isEmpty && h0.worker) = true then s.back + 1 else s.back }) this
              · simp only [show (s.wear A).isSync t = s.isSync t from rfl]
                split
                · rw [wear_begins]
                  cases s.begins t with
                  | none => rfl
                  | some a => exact congrArg some (wear_goes ha _)
                · exact congrArg some (wear_goesAs (s := ({ s with line := s.line ++ [{ free := [t], settle := fs.isEmpty && h0.worker, late := true }] } : LSt M L V)) ha _ _)
          | runs c l =>
            simp only
            rw [show (s.wear A).tasks = s.tasks from rfl, show (s.wear A).has = s.has from rfl]
            cases a : P.act l with
            | mem f =>
              simp only
              cases hf : f s.mem with
              | none => simp only [show (s.wear A).mem = s.mem from rfl, hf]; rfl
              | some q => simp only [show (s.wear A).mem = s.mem from rfl, hf]; exact congrArg some (wear_goes (s := ({ s with mem := q.1 } : LSt M L V)) ha _)
            | spawn kind code k =>
              simp only
              split
              · exact wear_beginsOn ha (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind, code := some (none, fun _ => code) }) s.nextTask (.runs c (k s.nextTask) :: fs)
              · exact congrArg some (wear_goes (s := ({ (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind, code := some (none, fun _ => code) }) with line := s.line ++ [{ free := [s.nextTask], settle := false }] } : LSt M L V)) ha _)
            | dep t1 kind code k =>
              simp only
              cases hx : s.tasks t1 with
              | none => rfl
              | some x =>
                simp only [Option.bind_some]
                split
                · exact congrArg some (wear_goes (s := (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask _).setTask t1 _) ha _)
                · split
                  · exact wear_beginsOn ha (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind, code := some (some t1, fun v => match v with | some v => code v | none => k s.nextTask) }) s.nextTask (.runs c (k s.nextTask) :: fs)
                  · exact congrArg some (wear_goes (s := ({ (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind, code := some (some t1, fun v => match v with | some v => code v | none => k s.nextTask) }) with line := s.line ++ [{ free := [s.nextTask], settle := false }] } : LSt M L V)) ha _)
            | promise k => exact congrArg some (wear_goes (s := ({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask _) ha _)
            | resolve t v k =>
              simp only
              split
              · rfl
              · next hp =>
                split
                · exact congrArg some (wear_goes ha _)
                · exact endW _ _ _ (fun _ => by cases h : s.tasks t with | none => simp [h] at hp | some _ => rfl)
            | peek t k => exact congrArg some (wear_goes ha _)
            | wait t k =>
              simp only
              cases (s.tasks t).bind (·.val) with
              | some v => exact congrArg some (wear_goes ha _)
              | none =>
                simp only [show (s.wear A).pool c = s.pool c from rfl]
                split
                · exact congrArg some (wear_setThread ha _ hq0)
                · exact congrArg some (wear_setThread (s := ({ s with line := s.line ++ [{ free := [], settle := false, waits := true }] } : LSt M L V)) ha _ hq0)
            | waitAny ts k =>
              simp only
              cases ts.find? s.has with
              | some t => exact congrArg some (wear_goes ha _)
              | none => exact congrArg some (wear_setThread ha _ hq0)
            | phase t k =>
              simp only
              split
              · exact congrArg some (wear_goes ha _)
              · cases s.tasks t with
                | none => rfl
                | some x =>
                  simp only [Option.bind_some]
                  split
                  · exact congrArg some (wear_goes ha _)
                  · rw [lk]
                    show (s.locked.tasks t).bind _ = _
                    cases s.locked.tasks t with
                    | none => rfl
                    | some x =>
                      simp only [Option.bind_some]
                      rw [wear_goes ha, wear_gives]; rfl
            | cancel t k =>
              simp only
              cases s.tasks t with
              | none => rfl
              | some x =>
                simp only [Option.bind_some]
                split
                · exact congrArg some (wear_goes ha _)
                · exact congrArg some (wear_goes (s := s.setTask t _) ha _)
            | canceled k => exact congrArg some (wear_goes ha _)
            | drop t k =>
              simp only
              cases s.tasks t with
              | none => rfl
              | some x =>
                simp only [Option.bind_some]
                split
                · exact congrArg some (wear_goes ha _)
                · split
                  · exact congrArg some (wear_goes (s := ({ (s.setTask t _) with tasks := _ } : LSt M L V)) ha _)
                  · rw [lk]
                    show (s.locked.tasks t).bind _ = _
                    cases s.locked.tasks t with
                    | none => rfl
                    | some x2 =>
                      simp only [Option.bind_some]
                      refine congrArg some (Eq.trans ?_ (wear_gives (A := A)))
                      exact congrArg gives (wear_goes (s := ({ (s.locked.setTask t _) with tasks := _ } : LSt M L V)) ha _)
            | ret v => cases c with
              | none => exact congrArg some (wear_goes ha _)
              | some t =>
                refine endW _ _ _ fun e => ?_
                obtain ⟨x, hx, _⟩ := g.task t _ (g.runs_there hi (by rw [hf]; exact List.mem_cons_self ..))
                rw [hx]; rfl
            | retTask t1 =>
              simp only
              cases c with
              | none => cases (s.tasks t1).bind (·.val) <;> rfl
              | some t => cases (s.tasks t1).bind (·.val) with
                | none => exact congrArg some (wear_goes ha _)
                | some v =>
                  refine endW _ _ _ fun e => ?_
                  obtain ⟨x, hx, _⟩ := g.task t _ (g.runs_there hi (by rw [hf]; exact List.mem_cons_self ..))
                  rw [hx]; rfl
            | shut k =>
              obtain ⟨loc2, g2⟩ := g.go s.line rfl
              have g2 : s.locked.GoodAt P [] loc2 := g2
              have hi2 := locked_thread g hi
              simp only
              rw [lk]
              have e1 : (({ (s.locked.wear A) with shut := true } : LSt M L V).goes i (.runs c k :: fs)) = (({ s.locked with shut := true } : LSt M L V).goes i (.runs c k :: fs)).wear A := wear_goes (s := ({ s.locked with shut := true } : LSt M L V)) ha _
              have th : ∀ j, j ≠ i → ((({ s.locked with shut := true } : LSt M L V).goes i (.runs c k :: fs))).threads j = s.locked.threads j := fun j n => by simp only [LSt.goes, goesAs, upd, n, ↓reduceIte]
              rw [e1, wear_starts (fun t a => ?_) (fun t n => ?_), wear_gives]
              · rfl
              · have q := g2.has_thread (t := t) a
                have n : t + 1 ≠ i := fun e => by rw [e, hi2] at q; cases q.1
                exact ⟨(th _ n).trans q.1, q.2⟩
              · by_cases e : t + 1 = i
                · rw [e]; exact ha
                · refine hA t ?_
                  rw [th _ e] at n
                  cases h : s.threads (t + 1) with
                  | none => rfl
                  | some y => rw [locked_thread g h] at n; cases n
            | join k =>
              simp only
              rw [lk]
              have e : ((List.range ((s.locked.wear A).nextTask + 1)).all fun j => j == i || ((s.locked.wear A).threads j).isNone) = (List.range (s.locked.nextTask + 1)).all fun j => j == i || (s.locked.threads j).isNone := by
                congr 1; funext j
                show (j == i || (wearTh A j (s.locked.threads j)).isNone) = _
                unfold wearTh; cases s.locked.threads j <;> rfl
              rw [e, show (s.locked.wear A).made = s.locked.made from rfl, show (s.locked.wear A).back = s.locked.back from rfl]
              split
              · rw [wear_goes ha, wear_gives]; rfl
              · rfl

/-! ## The other movers -/

theorem wear_hidden (hA : ∀ t, s.Has t → A (t + 1) = false) : Hidden (L := L) (V := V) (fun _ x => x) (wearTh A) s.Has :=
  ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun t a l w b => by simp [wearTh, hA t a], fun t a => by simp [wearTh, hA t a]⟩

theorem wear_sees (g : ∀ t, s.Has t → s.threads (t + 1) = none ∧ t < s.nextTask) : s.Sees (fun _ x => x) (wearTh A) id [] 0 0 s.Has :=
  ⟨fun p t ht => .inl ⟨p, ht⟩, fun _ _ _ _ _ _ _ => rfl, by unfold LSt.count tr; simp only [wearTh_any (fun h => h.lends) fun _ _ => rfl]; rfl,
    by unfold LSt.withTask LSt.count LSt.coming tr; simp only [wearTh_any (fun h => h.worker) fun _ _ => rfl, List.append_nil, Nat.add_zero],
    by unfold LSt.busy LSt.count LSt.coming LSt.leaving tr; simp only [wearTh_any (fun h => h.worker && !h.lends) fun _ _ => rfl, List.append_nil, Nat.add_zero, List.map_nil, List.sum_nil], fun t a => by rw [(g t a).1]; rfl, fun t a => (g t a).2⟩

theorem wear_works1 (g : s.GoodAt P [] loc) (hA : ∀ t, s.threads (t + 1) = none → A (t + 1) = false) {e : Entry} {es : List Entry} (h : s.line = e :: es) :
    ({ (s.wear A) with line := es } : LSt M L V).works1 e = (({ s with line := es } : LSt M L V).works1 e).wear A := by
  have q := works1_tr (wear_hidden (A := A) fun t a => hA t (g.has_thread a).1) id_plain ((wear_sees (A := A) fun t a => g.has_thread a).line es) e fun t ht => .inr ⟨e, by rw [h]; exact List.mem_cons_self .., ht⟩
  have e1 : ({ (s.wear A) with line := es } : LSt M L V) = ({ s with line := es } : LSt M L V).wear A := rfl
  rw [e1, wear_tr, wear_tr]; exact q.1

/-- **slean's steps never read the mark:** with it and without it they're the same, as long as whoever moves hasn't got it. -/
theorem moves_wear (gi : s.Inv P) (hA : ∀ t, s.threads (t + 1) = none → A (t + 1) = false) {w : Line.Who} (ha : ∀ i, w = .thread i → A i = false)
    (hq : ∀ i h, w = .thread i → s.threads i = some h → h.asked = false) : Line.moves P (s.wear A) w = (Line.moves P s w).map (wear A) := by
  obtain ⟨loc, g⟩ := gi.good
  have lk := wear_locked g hA
  cases w with
  | thread i => exact step_wear g hA (ha i rfl) fun h => hq i h rfl
  | back =>
    simp only [Line.moves]
    unfold Line.returns
    rw [show (s.wear A).back = s.back from rfl]
    split <;> rfl
  | line =>
    simp only [Line.moves]
    unfold Line.works
    rw [show (s.wear A).line = s.line from rfl]
    cases hl : s.line with
    | nil => rfl
    | cons e es =>
      simp only [Option.map_some, Option.some.injEq]
      exact wear_works1 g hA hl
  | gives =>
    simp only [Line.moves]
    unfold Line.ends
    have e1 : (s.wear A).due = s.due := by
      unfold due count
      congr 2; funext j; exact wearTh_any (fun h => h.told && h.lends) (fun _ _ => rfl) j _
    rw [e1, wear_gives, show (s.wear A).line = s.line from rfl]
    split
    · rfl
    · rfl

end Tasks.LSt

#print axioms Tasks.LSt.moves_wear
