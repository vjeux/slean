import TasksAsLeans.AddsSync

/-!
# A task that has a thread for itself begins

slean's thread takes the closure out of the task, without the manager's lock. Official Lean's thread waits for the lock and does the same. A task that has died by then never runs.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L} {l : L} {fs : List (LFr L)} {t : Tid} {x : Task L V}

/-- What's known of its thread: there's nothing else on it. -/
theorem GoodAt.onOwn (g : s.GoodAt P [] loc) (hi : s.threads i = some h0) (hw : h0.waits = none) (hf : h0.frames = .starts t :: fs) :
    loc t = some (.runs i) ∧ fs = [] ∧ i = t + 1 ∧ (h0.lends = false ∧ h0.told = false ∧ h0.asked = false) ∧ ∃ x, s.tasks t = some x ∧ CanBegin s.tasks x := by
  have ok := g.thread i h0 hi
  have st := ok.stack; have bg := ok.begun; have w := ok.waits
  unfold WaitsOk at w; rw [hw] at w
  rw [hf] at st bg
  exact ⟨g.runs_there hi (by rw [hf]; exact List.mem_cons_self ..), st.1, st.2, w, bg.1⟩

/-- **It has died:** its thread is over. -/
theorem starts_dead (g : s.Inv P) (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .starts t :: fs)
    (hx : s.tasks t = some x) (dead : x.dead = true) (na : ∀ s1, Line.step P s i = some s1 → s1.UnTold) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  obtain ⟨_, rfl, _, _, _⟩ := gg.onOwn hi hw hf
  have hs : Line.step P s i = Line.end_ s i [] t none := by
    unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hx, dead]
  rw [hs] at na ⊢
  refine dead_done g hi hw (by simp [hx, dead]) (by rw [hf]; rfl) (by rw [hf]; rfl) trivial (by simp) (fun u hu => by cases hu) (fun S hS dS k => ?_) na
  have at_ : (S.raw P).threads i = some { frames := [.starts t], worker := h0.worker } := by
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

/-- **It lives:** it begins. -/
theorem starts_alive (g : s.Inv P) (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .starts t :: fs)
    (hx : s.tasks t = some x) (xd : x.dead = false) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  obtain ⟨place, rfl, mine, ⟨n1, n2, n3⟩, z, hz, cb⟩ := gg.onOwn hi hw hf
  rw [hx] at hz; cases hz
  obtain ⟨x', hx', xv, xp, _⟩ := gg.task t _ place
  rw [hx] at hx'; cases hx'
  have nt : ¬ s.Has t := fun h => by rcases gg.has_loc h with ⟨p, q⟩ | q <;> rw [place] at q <;> cases q
  obtain ⟨f, c, hc, _⟩ := cb.resolve_left (by simp [xd])
  obtain ⟨l, hl⟩ : ∃ l, l = c (f.bind fun f => (s.tasks f).bind (·.val)) := ⟨_, rfl⟩
  have hb : s.begins t = some (s.setTask t { x with code := none }, l) := by simp [LSt.begins, hx, hc, hl]
  refine ⟨s.then_ (starts1 t) i (some { frames := [.runs (some t) l], worker := h0.worker }) 0 0, ?_, ?_⟩
  · unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hx, xd, hb]
    simp only [LSt.goes, goesAs, isWorker, setTask, hi, Option.any_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, then_, tr, id, List.append_nil, Nat.add_zero]
    congr 2
    funext d; simp only [upd, starts1]; split
    · next e => subst e; rw [hx]; simp [xd]
    · rfl
  have hid : ∀ loc, s.GoodAt P [] loc → s.Hides (starts1 t) i (some { frames := [.runs (some t) l], worker := h0.worker }) [] 0 0 := fun loc gg => by
    refine ⟨⟨h0, hi, by simp [n1], by simp, by simp [n1]⟩, fun d a => ?_, fun d a z => ?_, fun d z => ?_, fun d z hz _ => ?_, rfl⟩
    · unfold starts1; split <;> rfl
    · have n : d ≠ t := fun e => nt (e ▸ a); exact ⟨z, by simp [starts1, n], rfl, rfl, rfl, by simp [starts1, n]⟩
    · rw [starts1_val, starts1_val]; rfl
    · rw [starts1_val]; rfl
  have kp := locked_keeps s
  have hx2 : s.locked.tasks t = some x := (locked_other nt).trans hx
  have hi2 := locked_thread gg hi
  refine Hides.done g hid (fun loc gg => ⟨loc, ?_⟩) (fun loc g' nx => ?_)
  · obtain ⟨place, _, _, _, _⟩ := gg.onOwn hi hw hf
    have at' : ∀ pl, (s.then_ (starts1 t) i (some { frames := [.runs (some t) l], worker := h0.worker }) 0 0).at_ [] pl = s.at_ [] pl := fun pl => by
      rw [then_at]
      cases pl with
      | dep u =>
        show (starts1 t u (s.tasks u)).elim [] _ = s.depsOf u
        unfold depsOf starts1; split
        · next e => subst e; rw [hx]; rfl
        · rfl
      | left j => dsimp only; split
                  · next e => subst e; simp only [at_, hi, Option.elim_some, hf]; rfl
                  · rfl
      | runs j => dsimp only; split
                  · next e => subst e; simp only [at_, hi, Option.elim_some, hf]; rfl
                  · rfl
      | _ => rfl
    have tt : starts1 t t (s.tasks t) = some { x with code := none } := by simp [starts1, hx]
    have la := starts1_later s.tasks t
    refine gg.then_ hi (· = t) (some t) ⟨fun pl t => by rw [at']; exact gg.mem pl t, fun pl => by rw [at']; exact gg.nodup pl⟩ la
      (fun u e => ⟨Option.some.inj e, fun j hj => by cases e; rw [place] at hj; cases hj; rfl⟩) (fun d n => ⟨rfl, by simp [starts1, n], fun y hy => ⟨y, by simp [starts1, n], rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩)
      (fun d e => ?_) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ?_) ?_
    · subst e
      refine ⟨(gg.there d).mp (by simp [hx]), _, tt, fun e => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun pl e => ?_, fun pl e n => ?_⟩
      · have e' : x.val.isSome = true := e; rw [xv] at e'; cases e'
      · rw [place] at e; cases e; exact ⟨xv, xp, trivial⟩
      · rw [place] at e; cases e
        have n' : i ≠ d + 1 := fun e => n (by rw [e])
        exact absurd mine n'
    · cases hy
      refine ⟨by simp, ⟨.inr ⟨rfl, mine⟩, trivial⟩, by simp, fun u hu => ?_, ?_, ⟨rfl, rfl, rfl⟩, fun z => ?_⟩
      · rcases List.mem_cons.mp (show u ∈ t :: running [] from hu) with e | e
        · subst e; exact ⟨_, tt, rfl⟩
        · cases e
      · refine ok.worker.trans ?_
        by_cases z : i = 0
        · subst z; rfl
        · rw [show Table.pool (fun d => starts1 t d (s.tasks d)) (some (i - 1)) = Table.pool s.tasks (some (i - 1)) from la.pool fun u hu => by cases hu; exact gg.its hi z]
      · have q := ok.plain z
        show (starts1 t (i - 1) (s.tasks (i - 1))).any _ = false
        cases hu : s.tasks (i - 1) with
        | none => unfold starts1; split <;> rfl
        | some z => rw [hu] at q; unfold starts1; split <;> simpa using q
    · rw [((hid loc gg).sees gg).withTask]; exact gg.made
  · -- official Lean's step
    rw [raw_at1 _ fun j z n hj => g'.sameThread (starts1_later _ t) (fun u z hz hv => by
      show (starts1 t u (s.locked.tasks u)).bind _ = _
      rw [starts1_val, hz]; rfl) hj]
    have at_ := frame_raw (P := P) hi2 hw hf (F := .starts t) rfl
    have l0 : (s.locked.raw P).lock = none := rfl
    have tq : (s.locked.raw P).tasks = s.locked.tasks := rfl
    have th : ∀ S : LSt M L V, S.thread P { frames := [.runs (some t) l], worker := h0.worker } = some { frames := [.runs (some t) l], worker := h0.worker } := fun S => by simp [LSt.thread, LFr.abs]
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, tq, hx2, xd]
    unfold State.begins
    simp only [tq, hx2, Option.bind_eq_bind, Option.bind_some, hc, State.setTask, State.goes, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have tab : upd s.locked.tasks t (some { x with code := none }) = fun d => starts1 t d (s.locked.tasks d) := by
      funext d; simp only [upd, starts1]; split
      · next e => subst e; rw [hx2]; rfl
      · rfl
    have lq : c (f.bind fun f => (s.locked.tasks f).bind (·.val)) = l := by
      rw [hl]; cases f with
      | none => rfl
      | some f => exact congrArg c (kp.val f)
    rw [← lq, ← tab]
    simp only [Option.pure_def, Option.bind_some, at_, Option.any_some, th, lq]
    rfl

end Tasks.LSt

#print axioms Tasks.LSt.starts_dead
#print axioms Tasks.LSt.starts_alive
