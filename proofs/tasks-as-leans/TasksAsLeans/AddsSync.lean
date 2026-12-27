import TasksAsLeans.Adds

/-! # A `bind` whose inner task has ended by the time that it would wait: a `sync` one goes on at once -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L} {l : L} {w : Bool}
  {fs : List (LFr L)} {t t1 : Tid} {x y : Task L V}

theorem adds_sync (g : s.Inv P) (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .adds t t1 :: fs)
    (hv : s.has t1 = true) (sy : s.isSync t = true) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  have top := gg.onTop hi hw hf (.inr rfl)
  obtain ⟨n1, n2, n3⟩ := top.waits
  obtain ⟨x, hx, xv, xp, _⟩ := gg.task t _ top.place
  have nt : ¬ s.Has t := fun h => by rcases gg.has_loc h with ⟨p, q⟩ | q <;> rw [top.place] at q <;> cases q
  have ⟨xd, xk⟩ : x.dead = false ∧ x.kind = .sync := by unfold isSync at sy; rw [hx] at sy; simpa using sy
  obtain ⟨c, hc⟩ : ∃ c, x.code = some (some t1, c) := by
    have bg := ok.begun; rw [hf] at bg
    obtain ⟨⟨z, hz, q⟩, _⟩ := bg; rw [hx] at hz; cases hz
    exact q.resolve_left (by simp [xd])
  have nf : fs ≠ [] := by
    rcases top.mine with ⟨_, q⟩ | ⟨rfl, e⟩
    · exact q
    · -- (a `sync` one has no thread of its own)
      have z : i ≠ 0 := by rw [e]; simp
      have := ok.plain z; rw [e] at this; simp [hx, xk] at this
  have fe : fs.isEmpty = false := by simpa [List.isEmpty_iff] using nf
  obtain ⟨y, hy, hyv⟩ : ∃ y, s.tasks t1 = some y ∧ y.val.isSome = true := by
    unfold LSt.has at hv
    cases h : s.tasks t1 with
    | none => rw [h] at hv; cases hv
    | some y => rw [h] at hv; exact ⟨y, rfl, by simpa using hv⟩
  obtain ⟨l, hl⟩ : ∃ l, l = c ((s.tasks t1).bind (·.val)) := ⟨_, rfl⟩
  have hb := begins_is (Q := s) hx hc
  refine ⟨s.then_ (starts1 t) i (some { frames := .runs (some t) l :: fs, worker := h0.worker }) 0 0, ?_, ?_⟩
  · unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hy, show y.val.isNone = false by cases h : y.val <;> simp_all, sy, hb]
    simp only [LSt.goes, goesAs, isWorker, hi, Option.any_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, then_, tr, id, List.append_nil, Nat.add_zero, hl, hy]
    congr 1
  have hid : ∀ loc, s.GoodAt P [] loc → s.Hides (starts1 t) i (some { frames := .runs (some t) l :: fs, worker := h0.worker }) [] 0 0 := fun loc gg => by
    refine ⟨⟨h0, hi, by simp [n1], by simp, by simp [n1]⟩, fun d a => ?_, fun d a z => ?_, fun d z => ?_, fun d z hz _ => ?_, rfl⟩
    · unfold starts1; split <;> rfl
    · have n : d ≠ t := fun e => nt (e ▸ a); exact ⟨z, by simp [starts1, n], rfl, rfl, rfl, by simp [starts1, n]⟩
    · rw [starts1_val, starts1_val]; rfl
    · rw [starts1_val]; rfl
  have kp := locked_keeps s
  have hx2 : s.locked.tasks t = some x := (locked_other nt).trans hx
  have hi2 := locked_thread gg hi
  refine Hides.done g hid (fun loc gg => ⟨loc, ?_⟩) (fun loc g' nx => ?_)
  · have top := gg.onTop hi hw hf (.inr rfl)
    have at' : ∀ pl, (s.then_ (starts1 t) i (some { frames := .runs (some t) l :: fs, worker := h0.worker }) 0 0).at_ [] pl = s.at_ [] pl := fun pl => by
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
      (fun u e => ⟨Option.some.inj e, fun j hj => by cases e; rw [top.place] at hj; cases hj; rfl⟩) (fun d n => ⟨rfl, by simp [starts1, n], fun y hy => ⟨y, by simp [starts1, n], rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩)
      (fun d e => ?_) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ?_) ?_
    · subst e
      refine ⟨(gg.there d).mp (by simp [hx]), _, tt, fun e => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun pl e => ?_, fun pl e n => ?_⟩
      · have e' : x.val.isSome = true := e; rw [xv] at e'; cases e'
      · rw [top.place] at e; cases e; exact ⟨xv, xp, trivial⟩
      · rw [top.place] at e; cases e
        have n' : i ≠ d + 1 := fun e => n (by rw [e])
        rw [then_other (Ne.symm n')]; exact gg.own d _ top.place n
    · cases hy
      refine ⟨by simp, ⟨?_, la.stack top.stack⟩, top.calm, fun u hu => ?_, ?_, ⟨rfl, rfl, rfl⟩, fun z => ?_⟩
      · exact .inl ⟨by show (starts1 t t (s.tasks t)).any _ = true; rw [tt]; simp [xk], nf⟩
      · rcases List.mem_cons.mp (show u ∈ t :: running fs from hu) with e | e
        · subst e; exact ⟨_, tt, rfl⟩
        · have n : u ≠ t := fun q => top.notIn (q ▸ e)
          obtain ⟨y, hy, hc'⟩ := top.begun u e
          exact ⟨y, by show starts1 t u (s.tasks u) = _; simp [starts1, n, hy], hc'⟩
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
    have at_ := frame_raw (P := P) hi2 hw hf (F := .adds t t1) rfl
    have l0 : (s.locked.raw P).lock = none := rfl
    have tq : (s.locked.raw P).tasks = s.locked.tasks := rfl
    obtain ⟨y2, hy2, hyv2⟩ : ∃ y2, s.locked.tasks t1 = some y2 ∧ y2.val = y.val := by
      have q := kp t1
      rw [hy] at q
      cases h : s.locked.tasks t1 with
      | none => rw [h] at q; cases q
      | some z => rw [h] at q; simp only [Option.map_some, Option.some.injEq] at q; exact ⟨z, rfl, (congrArg Task.val q : _)⟩
    have yn : y2.val.isNone = false := by rw [hyv2]; cases h : y.val <;> simp_all
    have th : ∀ S : LSt M L V, S.thread P { frames := .runs (some t) l :: fs, worker := h0.worker } = some { frames := .runs (some t) l :: fs.filterMap LFr.abs, worker := h0.worker } := fun S => by simp [LSt.thread, LFr.abs]
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, tq, hy2, yn]
    have en : Official.enqueue (s.locked.raw P) i (fs.filterMap LFr.abs) t = some { s.locked.raw P with tasks := fun d => starts1 t d (s.locked.tasks d), threads := upd (s.locked.raw P).threads i (some { frames := .runs (some t) l :: fs.filterMap LFr.abs, worker := h0.worker }) } := by
      unfold Official.enqueue
      simp only [tq, hx2, Option.bind_eq_bind, Option.bind_some, xd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, xk]
      unfold State.begins
      simp only [tq, hx2, Option.bind_eq_bind, Option.bind_some, hc, State.setTask, State.frees, State.goes, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have tab : upd s.locked.tasks t (some { x with code := none }) = fun d => starts1 t d (s.locked.tasks d) := by
        funext d; simp only [upd, starts1]; split
        · next e => subst e; rw [hx2]; rfl
        · rfl
      have lq : c ((s.locked.tasks t1).bind (·.val)) = l := by rw [hl, kp.val t1]
      rw [← lq, ← tab]
      simp only [Option.pure_def, Option.bind_some, at_, Option.any_some]
      rfl
    rw [en]
    have fe2 : (fs.filterMap LFr.abs).isEmpty = false := (abs_isEmpty top.stack).trans fe
    simp only [Option.bind_some, Official.unlock, l0, th, fe2, Bool.false_and, reduceCtorEq, Bool.false_eq_true, ↓reduceIte]
    rfl

end Tasks.LSt

#print axioms Tasks.LSt.adds_sync
