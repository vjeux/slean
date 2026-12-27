import TasksAsLeans.Dep

/-! # `Task.map` and `Task.bind` of a task without a value: the new one waits in its list -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc loc' : Tid → Option Place}

/-- `t` is there as `new`, first of those that wait for `t1`. -/
def joins (t t1 : Tid) (new : Task L V) : Tid → Option (Task L V) → Option (Task L V) := fun d y =>
  if d = t then some new else if d = t1 then y.map fun y => { y with deps := t :: y.deps } else y

/-- Official Lean's code for the new task: what it runs with the value of `t1`. -/
abbrev depCode (t1 : Tid) (code : V → L) (d : L) : Option (Option Tid × (Option V → L)) := some (some t1, fun v => match v with | some v => code v | none => d)

theorem dep_done (g : s.Inv P) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) {t1 : Tid} {kind : Kind} {code : V → L}
    {k : Tid → L} {x : Task L V} (a : P.act l = .dep t1 kind code k) (hx : s.tasks t1 = some x) (hv : x.val = none) :
    Done P i s (((({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind, code := depCode t1 code (k s.nextTask) }).setTask t1
      { x with deps := s.nextTask :: x.deps }).goes i (.runs c (k s.nextTask) :: fs)) := by
  generalize hnew : ({ kind, code := depCode t1 code (k s.nextTask) } : Task L V) = new
  have nd : new.dead = false := by subst hnew; rfl
  have nc : new.code = depCode t1 code (k s.nextTask) := by subst hnew; rfl
  have np : new.promise = false := by subst hnew; rfl
  have nv : new.val = none := by subst hnew; rfl
  obtain ⟨loc0, g0⟩ := g.good
  have lt1 : t1 < s.nextTask := (g0.there t1).mp (by simp [hx])
  have ne : t1 ≠ s.nextTask := Nat.ne_of_lt lt1
  have e1 : ((({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask new).setTask t1 { x with deps := s.nextTask :: x.deps }).goes i (.runs c (k s.nextTask) :: fs) =
      s.then_ (joins s.nextTask t1 new) i (some { frames := .runs c (k s.nextTask) :: fs, worker := w }) 1 0 := by
    unfold then_; rw [← goes_at1 h]
    simp only [setTask, List.append_nil, Nat.add_zero]
    congr 2; funext d
    simp only [upd, joins]
    by_cases d1 : d = t1
    · subst d1; simp [ne, hx]
    · simp only [d1, ↓reduceIte]
  rw [e1]
  -- all others are as they were, `t1` but for its list
  have same : ∀ d x, d ≠ s.nextTask → ∃ y, joins s.nextTask t1 new d (some x) = some y ∧ y.kind = x.kind ∧ y.dead = x.dead ∧ y.code = x.code ∧ y.val = x.val ∧
      y.deps = (if d = t1 then s.nextTask :: x.deps else x.deps) ∧ y.promise = x.promise := fun d x n => by
    unfold joins; simp only [n, ↓reduceIte]; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have la : ∀ S : LSt M L V, S.tasks s.nextTask = none → TLater S.tasks (fun d => joins s.nextTask t1 new d (S.tasks d)) none := fun S hn u y hy => by
    have n : u ≠ s.nextTask := fun e => by subst e; rw [hn] at hy; cases hy
    obtain ⟨z, hz, k1, k2, k3, k4, _⟩ := same u y n
    exact ⟨z, by dsimp only; rw [hy]; exact hz, k1, fun e => by rw [k4]; exact e, fun _ => ⟨k1, fun e => by rw [k4]; exact e, .inr ⟨k3, fun e => k2.trans e⟩⟩⟩
  have hasN : ∀ d, s.Has d → d ≠ s.nextTask := fun d a e => absurd (g0.has_thread a).2 (by rw [e]; exact Nat.lt_irrefl _)
  have hid : s.Hides (joins s.nextTask t1 new) i (some { frames := .runs c (k s.nextTask) :: fs, worker := w }) [] 1 0 := by
    refine ⟨goes_thread h, fun d a => ?_, fun d a y => ?_, fun d y => ?_, fun d y hy _ => ?_, rfl⟩
    · unfold joins; simp only [hasN d a, ↓reduceIte]; split <;> rfl
    · unfold joins; simp only [hasN d a, ↓reduceIte]; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    · unfold joins; split
      · rfl
      · split <;> rfl
    · have n : d ≠ s.nextTask := fun e => by subst e; rw [(g0.unused (Nat.le_refl _)).2.1] at hy; cases hy
      obtain ⟨z, hz, _, _, _, k4, _⟩ := same d y n
      rw [hz]; exact k4
  have hl : s.locked.At i c l fs w := locked_thread g0 h
  have hxl : ∃ x', s.locked.tasks t1 = some x' ∧ x'.val = none := by
    have q := locked_keeps s t1
    rw [hx] at q
    cases hy : s.locked.tasks t1 with
    | none => rw [hy] at q; cases q
    | some y => rw [hy] at q; simp only [Option.map_some, Option.some.injEq] at q; exact ⟨y, rfl, (congrArg Task.val q).trans hv⟩
  refine Hides.done g (fun loc gg => hid) (fun loc gg => ⟨upd loc s.nextTask (some (.dep t1)), ?_⟩) (fun loc g' nx => ?_)
  · have free := gg.unused (Nat.le_refl s.nextTask)
    have at' : ∀ pl, pl ≠ .dep t1 → (s.then_ (joins s.nextTask t1 new) i (some { frames := .runs c (k s.nextTask) :: fs, worker := w }) 1 0).at_ [] pl = s.at_ [] pl := fun pl npl => by
      rw [then_at]
      cases pl with
      | dep u =>
        have nu : u ≠ t1 := fun e => npl (e ▸ rfl)
        show (joins s.nextTask t1 new u (s.tasks u)).elim [] _ = s.depsOf u
        by_cases n : u = s.nextTask
        · subst n; simp only [joins, ↓reduceIte, depsOf, free.2.1, Option.elim_some, Option.elim_none]; subst hnew; rfl
        · simp only [joins, n, nu, ↓reduceIte, depsOf]
      | left j => dsimp only; split
                  · next e => subst e; simp only [at_, show s.threads j = _ from h]; rfl
                  · rfl
      | runs j => dsimp only; split
                  · next e => subst e; simp only [at_, show s.threads j = _ from h]; cases c <;> rfl
                  · rfl
      | _ => rfl
    have atd : (s.then_ (joins s.nextTask t1 new) i (some { frames := .runs c (k s.nextTask) :: fs, worker := w }) 1 0).at_ [] (.dep t1) = s.nextTask :: s.at_ [] (.dep t1) := by
      rw [then_at]
      show (joins s.nextTask t1 new t1 (s.tasks t1)).elim [] _ = _ :: s.depsOf t1
      simp [joins, ne, hx, depsOf]
    refine gg.then_ h (· = s.nextTask) none (placed_new gg.mem gg.nodup free.1 ⟨[], _, rfl, atd⟩ at') (la s free.2.1) (fun _ e => by cases e)
      (fun d n => ⟨by simp [upd, n], by unfold joins; simp only [n, ↓reduceIte]; split <;> rfl, fun y hy => ?_⟩) (fun d e => ?_) (fun d h1 h2 => Nat.le_antisymm (Nat.le_of_lt_succ h2) h1)
      (fun y hy => ?_) ?_
    · obtain ⟨z, hz, _, k2, _, k4, k5, k6⟩ := same d y n
      refine ⟨z, hz, k4, k6, fun hs e => ?_, fun _ => .inr k2⟩
      have n1 : d ≠ t1 := fun e => by subst e; rw [hx] at hy; cases hy; rw [hv] at hs; cases hs
      rw [k5, ite_no n1]; exact e
    · subst e
      have ov : new.val.isSome → new.deps = [] ∧ new.code = none := by rw [nv]; exact fun e => nomatch e
      have op : new.promise = true → new.code = none := by rw [np]; exact fun e => nomatch e
      have od : new.dead = true → new.code = none := by rw [nd]; exact fun e => nomatch e
      have ow : upd loc s.nextTask (some (.dep t1)) s.nextTask = none → new.code = none := by simp [upd]
      refine ⟨Nat.lt_succ_self _, new, by simp [joins], ov, op, od, ow, fun pl e => ?_, fun pl _ _ => ?_⟩
      · simp only [upd, ↓reduceIte, Option.some.injEq] at e; subst e
        exact ⟨nv, np, .inr ⟨_, nc⟩⟩
      · have il : i ≤ s.nextTask := Nat.le_of_not_lt fun q => by have := gg.threads i q; rw [show s.threads i = _ from h] at this; cases this
        rw [then_other (Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le il)))]; exact free.2.2
    · cases hy; exact gg.goesOn h (la s free.2.1) (fun _ _ => by simp) _
    · rw [(hid.sees gg).withTask]; exact gg.made
  · obtain ⟨x', hx', hv'⟩ := hxl
    have free := g'.unused (Nat.le_refl s.locked.nextTask)
    rw [nx] at free
    rw [raw_at1 _ fun j y n hj => g'.sameThread (la _ free.2.1) (fun u y hy hv => by
      have n : u ≠ s.nextTask := fun e => by subst e; rw [free.2.1] at hy; cases hy
      obtain ⟨z, hz, _, _, _, k4, _⟩ := same u y n
      show (joins s.nextTask t1 new u (s.locked.tasks u)).bind _ = _
      rw [hy, hz]; exact k4) hj]
    have tx : (s.locked.raw P).tasks t1 = some x' := hx'
    have l0 : (s.locked.raw P).lock = none := rfl
    have nr : (s.locked.raw P).nextTask = s.nextTask := nx
    -- official Lean's `add_dep`, whatever the new task is
    have key : ∀ nw : Task L V, Official.addDep (({ s.locked.raw P with nextTask := s.nextTask + 1 } : State M L V).setTask s.nextTask nw) i
        (.runs c (k s.nextTask) :: fs.filterMap LFr.abs) t1 s.nextTask =
        some ({ s.locked.raw P with
          nextTask := s.nextTask + 1, tasks := upd (upd s.locked.tasks s.nextTask (some nw)) t1 (some { x' with deps := s.nextTask :: x'.deps })
          threads := upd (s.locked.raw P).threads i (some { frames := .runs c (k s.nextTask) :: fs.filterMap LFr.abs, worker := w }) }) := fun nw => by
      have t1' : (({ s.locked.raw P with nextTask := s.nextTask + 1 } : State M L V).setTask s.nextTask nw).tasks t1 = some x' := by
        simp only [State.setTask, upd, ne, ↓reduceIte]; exact hx'
      simp only [Official.addDep, t1', Option.bind_eq_bind, Option.bind_some, hv']
      simp only [State.goes, State.setTask, raw_at hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
      rfl
    simp only [Official.moves, Official.step, raw_at hl, Option.bind_eq_bind, Option.bind_some, a, tx, l0, nr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine (key _).trans ?_
    have tab : ∀ nw : Task L V, nw = new → upd (upd s.locked.tasks s.nextTask (some nw)) t1 (some { x' with deps := s.nextTask :: x'.deps }) =
        fun d => joins s.nextTask t1 new d (s.locked.tasks d) := fun nw e => by
      subst e; funext d
      simp only [upd, joins]
      by_cases d1 : d = t1
      · subst d1; simp [ne, hx']
      · simp only [d1, ↓reduceIte]
    rw [nx]
    let F : (Tid → Option (Task L V)) → Option (State M L V) := fun T => some { s.locked.raw P with nextTask := s.nextTask + 1, tasks := T, threads := upd (s.locked.raw P).threads i (some { frames := .runs c (k s.nextTask) :: fs.filterMap LFr.abs, worker := w }) }
    exact congrArg F (tab _ hnew)

end Tasks.LSt

#print axioms Tasks.LSt.dep_done
