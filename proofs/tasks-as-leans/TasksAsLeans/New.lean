import TasksAsLeans.Short

/-!
# A new task that can run at once

`Task.spawn`, and `Task.map` or `Task.bind` of a task that has a value. A `sync` one begins on the thread that makes it; any other is handed in.
`new_sync_done`, `new_done`: for any task `x` whose code can begin; `lean`: what official Lean's thread does is `enqueue_core` of it, and then the lock is given back.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

/-- What's asked of the new task. -/
structure Fits (s : LSt M L V) (x : Task L V) (f : Option Tid) (cd : Option V → L) : Prop where
  val : x.val = none
  dead : x.dead = false
  promise : x.promise = false
  deps : x.deps = []
  canceled : x.canceled = false
  code : x.code = some (f, cd)
  from_ : ∀ u, f = some u → s.has u = true

/-- Official Lean's state with the new task there, its thread `i` goes on, the lock not yet taken. -/
abbrev newRaw (a : State M L V) (t : Tid) (x : Task L V) : State M L V := { a with nextTask := t + 1, tasks := upd a.tasks t (some x) }

theorem hasIn (k : Keeps s S) {u : Tid} (h : s.has u = true) : S.has u = true := by rw [has_iff, k.val, ← has_iff]; exact h

/-! ## A `sync` one -/

/-- Official Lean's `enqueue_core` of a `sync` one: it begins on the thread, which has given the lock back. -/
theorem enqueue_sync' {a : State M L V} {i : Thr} {F : List (Frame L)} {t : Tid} {x : Task L V} {f : Option Tid} {cd : Option V → L} {y : Thread L} (hx : a.tasks t = some x)
    (hd : x.dead = false) (hk : x.kind = .sync) (hc : x.code = some (f, cd)) (hi : a.threads i = some y) :
    Official.enqueue a i F t = some { a with
      lock := none, tasks := upd a.tasks t (some { x with code := none }),
      threads := upd a.threads i (some { frames := .runs (some t) (cd (f.bind fun u => (a.tasks u).bind (·.val))) :: F, worker := y.worker }) } := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := x
  simp only at hd hk hc
  subst hd; subst hk; subst hc
  have hb : a.begins t = some (a.setTask t ⟨.sync, x2, none, x4, x5, false, x7⟩, cd (f.bind fun u => (a.tasks u).bind (·.val))) := by
    simp [State.begins, hx]
  unfold Official.enqueue
  rw [hx]
  simp only [Option.bind_eq_bind, Option.bind_some, hb]
  have hi' : (a.setTask t ⟨.sync, x2, none, x4, x5, false, x7⟩).frees.threads i = some y := hi
  unfold State.goes
  rw [hi']
  rfl

theorem new_sync_done (g : s.Inv P) (h : s.At i c l fs w) {x : Task L V} {f : Option Tid} {cd : Option V → L} (hf : s.Fits x f cd) (hk : x.kind = .sync) (l' : L)
    (lean : ∀ S : LSt M L V, S.At i c l fs w → S.nextTask = s.nextTask → Keeps s S → Official.moves P (S.raw P) (.thread i) =
      (Official.enqueue (newRaw (S.raw P) s.nextTask x) i (.runs c l' :: fs.filterMap LFr.abs) s.nextTask).bind fun a => some (Official.unlock a i)) :
    Done P i s (s.then_ (put s.nextTask { x with code := none }) i (some { frames := .runs (some s.nextTask) (cd (f.bind fun u => (s.tasks u).bind (·.val))) :: .runs c l' :: fs, worker := w }) 1 0) := by
  obtain ⟨loc0, g0⟩ := g.good
  have h' : s.threads i = _ := h
  have il : i ≤ s.nextTask := Nat.le_of_not_lt fun q => by have := g0.threads i q; rw [h'] at this; cases this
  have hasN : ∀ d, s.Has d → d ≠ s.nextTask := fun d a e => absurd (g0.has_thread a).2 (by rw [e]; exact Nat.lt_irrefl _)
  generalize hl0 : cd (f.bind fun u => (s.tasks u).bind (·.val)) = l0
  have hid : s.Hides (put s.nextTask { x with code := none }) i (some { frames := .runs (some s.nextTask) l0 :: .runs c l' :: fs, worker := w }) [] 1 0 :=
    ⟨⟨_, h, by simp, by simp, by simp⟩, fun d a => by simp [put, hasN d a], fun d a y => ⟨y, by simp [put, hasN d a], rfl, rfl, rfl, by simp [put, hasN d a]⟩, put_plain _ _,
      fun d y hy _ => by
        have n : d ≠ s.nextTask := fun e => by subst e; rw [(g0.unused (Nat.le_refl _)).2.1] at hy; cases hy
        simp [put, n], rfl⟩
  have hlk : s.locked.At i c l fs w := locked_thread g0 h
  refine Hides.done g (fun loc _ => hid) (fun loc gg => ⟨upd loc s.nextTask (some (.runs i)), ?_⟩) (fun loc g' nx => ?_)
  · have free := gg.unused (Nat.le_refl s.nextTask)
    have la := put_later gg { x with code := none }
    have ok := gg.thread i _ h
    have at' : ∀ pl, pl ≠ .runs i → (s.then_ (put s.nextTask { x with code := none }) i (some { frames := .runs (some s.nextTask) l0 :: .runs c l' :: fs, worker := w }) 1 0).at_ [] pl = s.at_ [] pl := fun pl npl => by
      rw [then_at]
      cases pl with
      | dep u =>
        show (put s.nextTask _ u (s.tasks u)).elim [] _ = s.depsOf u
        unfold put depsOf
        split
        · next e => subst e; rw [free.2.1]; exact hf.deps
        · rfl
      | left j => dsimp only; split
                  · next e => subst e; simp only [at_, show s.threads j = _ from h]; rfl
                  · rfl
      | runs j => dsimp only; split
                  · next e => subst e; exact absurd rfl npl
                  · rfl
      | _ => rfl
    have atr : (s.then_ (put s.nextTask { x with code := none }) i (some { frames := .runs (some s.nextTask) l0 :: .runs c l' :: fs, worker := w }) 1 0).at_ [] (.runs i) = s.nextTask :: s.at_ [] (.runs i) := by
      rw [then_at]; simp only [↓reduceIte, Option.elim_some, at_, h', running]; cases c <;> rfl
    have ntr : (s.then_ (put s.nextTask { x with code := none }) i (some { frames := .runs (some s.nextTask) l0 :: .runs c l' :: fs, worker := w }) 1 0).tasks s.nextTask = some { x with code := none } := by
      show put _ _ _ _ = _; simp [put]
    refine gg.then_ h (· = s.nextTask) none (placed_new gg.mem gg.nodup free.1 ⟨[], _, rfl, atr⟩ at') la (fun _ e => by cases e)
      (fun d n => ⟨by simp [upd, n], by simp [put, n], fun y hy => ⟨y, by simp [put, n], rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩) (fun d e => ?_)
      (fun d h1 h2 => Nat.le_antisymm (Nat.le_of_lt_succ h2) h1) (fun y hy => ?_) (by rw [(hid.sees gg).withTask]; exact gg.made)
    · subst e
      refine ⟨Nat.lt_succ_self _, { x with code := none }, by simp [put], fun e => ⟨hf.deps, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun pl e => ?_, fun pl e _ => ?_⟩
      · simp only [upd, ↓reduceIte, Option.some.injEq] at e; subst e
        exact ⟨hf.val, hf.promise, trivial⟩
      · rw [then_other (Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le il)))]; exact free.2.2
    · cases hy
      have o := gg.goesOn h la (fun _ _ => by simp) l'
      have calm : LFr.calm (.runs c l' : LFr L) = true := rfl
      have calm0 : ∀ q ∈ (.runs c l' :: fs : List (LFr L)), q.calm = true := fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ calm) (ok.calm q)
      refine ⟨by simp, ⟨.inl ⟨by simp [put, hk], by simp⟩, o.stack⟩, calm0, ?_, o.worker, ⟨rfl, rfl, rfl⟩, o.plain⟩
      intro u hu
      have hu' : u = s.nextTask ∨ u ∈ running (.runs c l' :: fs) := by simpa [running] using hu
      rcases hu' with e | e
      · subst e; exact ⟨{ x with code := none }, by simp [put], rfl⟩
      · exact o.begun u e
  · have free := g'.unused (Nat.le_refl s.locked.nextTask)
    rw [nx] at free
    have la := put_later g' (x := { x with code := none })
    rw [nx] at la
    rw [raw_at1 _ fun j y n hj => g'.sameThread la (fun d y hy hv => by
      have n : d ≠ s.nextTask := fun e => by rw [e] at hy; rw [free.2.1] at hy; cases hy
      show (put _ _ d (s.locked.tasks d)).bind _ = _
      simp [put, n, hy]) hj]
    rw [lean _ hlk nx (locked_keeps s)]
    have tn : (newRaw (s.locked.raw P) s.nextTask x).tasks s.nextTask = some x := by simp [upd]
    have fv : (f.bind fun u => ((newRaw (s.locked.raw P) s.nextTask x).tasks u).bind (·.val)) = f.bind fun u => (s.tasks u).bind (·.val) := by
      cases f with
      | none => rfl
      | some u =>
        have n : u ≠ s.nextTask := fun e => by
          have := hf.from_ u rfl
          unfold LSt.has at this; rw [e, (g0.unused (Nat.le_refl _)).2.1] at this; cases this
        simp only [Option.bind_some, upd, n, ↓reduceIte]
        exact (locked_keeps s).val u
    have ti : (newRaw (s.locked.raw P) s.nextTask x).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w } := raw_at (P := P) hlk
    rw [enqueue_sync' tn hf.dead hk hf.code ti]
    simp only [Option.bind_some, fv, hl0]
    have tab : upd (newRaw (s.locked.raw P) s.nextTask x).tasks s.nextTask (some { x with code := none }) = fun d => put s.nextTask { x with code := none } d (s.locked.tasks d) := by
      funext d; simp only [upd, put]; split <;> rfl
    rw [tab, nx]
    rfl

/-! ## One that's queued or has a thread of its own -/

/-- The state with the new task there, the thread `i` as it goes on. -/
abbrev withNew (S : LSt M L V) (x : Task L V) (i : Thr) (c : Option Tid) (l' : L) (fs : List (LFr L)) (w : Bool) : LSt M L V :=
  S.then_ (put S.nextTask x) i (some { frames := .runs c l' :: fs, worker := w }) 1 0

theorem new_limbo (g : S.GoodAt P [] loc) (h : S.At i c l fs w) {x : Task L V} {f : Option Tid} {cd : Option V → L} (hf : S.Fits x f cd) (l' : L) :
    (S.withNew x i c l' fs w).GoodAt P [S.nextTask] (upd loc S.nextTask (some .limbo)) := by
  have h' : S.threads i = _ := h
  have il : i ≤ S.nextTask := Nat.le_of_not_lt fun q => by have := g.threads i q; rw [h'] at this; cases this
  have free := g.unused (Nat.le_refl S.nextTask)
  have la := put_later g x
  have at' : ∀ pl, pl ≠ .limbo → (S.withNew x i c l' fs w).at_ [S.nextTask] pl = S.at_ [] pl := fun pl npl => by
    rw [then_at]
    cases pl with
    | dep u =>
      show (put S.nextTask _ u (S.tasks u)).elim [] _ = S.depsOf u
      unfold put depsOf
      split
      · next e => subst e; rw [free.2.1]; exact hf.deps
      · rfl
    | left j => dsimp only; split
                · next e => subst e; simp only [at_, show S.threads j = _ from h]; rfl
                · rfl
    | runs j => dsimp only; split
                · next e => subst e; simp only [at_, show S.threads j = _ from h]; cases c <;> rfl
                · rfl
    | limbo => exact absurd rfl npl
    | _ => rfl
  have cnt : (S.withNew x i c l' fs w).withTask = S.withTask := by
    have hid : S.Hides (put S.nextTask x) i (some { frames := .runs c l' :: fs, worker := w }) [] 1 0 := put_hides g h x l'
    exact (hid.sees g).withTask
  refine g.then_ h (· = S.nextTask) none (placed_new (a := S.at_ []) g.mem g.nodup free.1 ⟨[], [], rfl, by rw [then_at]; rfl⟩ at') la (fun _ e => by cases e)
    (fun d n => ⟨by simp [upd, n], by simp [put, n], fun y hy => ⟨y, by simp [put, n], rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩) (fun d e => ?_)
    (fun d h1 h2 => Nat.le_antisymm (Nat.le_of_lt_succ h2) h1) (fun y hy => ?_) (by rw [cnt]; exact g.made)
  · subst e
    have ov : x.val.isSome → x.deps = [] ∧ x.code = none := by rw [hf.val]; exact fun e => nomatch e
    have op : x.promise = true → x.code = none := by rw [hf.promise]; exact fun e => nomatch e
    have od : x.dead = true → x.code = none := by rw [hf.dead]; exact fun e => nomatch e
    refine ⟨Nat.lt_succ_self _, x, by simp [put], ov, op, od, fun e => ?_, fun pl e => ?_, fun pl e _ => ?_⟩
    · simp [upd] at e
    · simp only [upd, ↓reduceIte, Option.some.injEq] at e; subst e
      refine ⟨hf.val, hf.promise, .inr ⟨f, cd, hf.code, fun u hu => la.has (hf.from_ u hu)⟩⟩
    · rw [then_other (Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le il)))]; exact free.2.2
  · cases hy; exact g.goesOn h la (fun _ _ => by simp) l'

/-- **Official Lean's side:** the task is queued or gets its thread, then the lock is given back, and whoever is idle comes. -/
theorem new_followed (g : S.GoodAt P [] loc) (line : S.line = []) (st : S.Settled) (h : S.At i c l fs w) {x : Task L V} {f : Option Tid} {cd : Option V → L}
    (hf : S.Fits x f cd) (hk : x.kind ≠ .sync) (l' : L)
    (lean : Official.moves P (S.raw P) (.thread i) =
      (Official.enqueue (newRaw (S.raw P) S.nextTask x) i (.runs c l' :: fs.filterMap LFr.abs) S.nextTask).bind fun a => some (Official.unlock a i)) :
    By P (.thread i) (S.raw P) (((S.withNew x i c l' fs w).works1 { free := [S.nextTask], settle := false }).raw P) := by
  have h' : S.threads i = _ := h
  have il : i ≤ S.nextTask := Nat.le_of_not_lt fun q => by have := g.threads i q; rw [h'] at this; cases this
  have gN := new_limbo g h hf l'
  have la := put_later g x
  have free := g.unused (Nat.le_refl S.nextTask)
  have ne : S.nextTask + 1 ≠ i := Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le il))
  have ti : (S.withNew x i c l' fs w).threads i = some { frames := .runs c l' :: fs, worker := w } := then_own
  have tx : (S.withNew x i c l' fs w).tasks S.nextTask = some x := by show put _ _ _ _ = _; simp [put]
  have ln : (S.withNew x i c l' fs w).line = [] := then_line.trans line
  have aside : (S.withNew x i c l' fs w).Aside i w false := ⟨Nat.le_succ_of_le il, by rw [ti]; simp, by rw [ti]; rfl⟩
  -- the state before `enqueue_core`
  have e0 : newRaw (S.raw P) S.nextTask x = on ((S.withNew x i c l' fs w).raw P 0 none) i (.runs c l :: fs.filterMap LFr.abs) w none := by
    rw [raw_at1 _ fun j y n hj => g.sameThread la (fun d y hy hv => by
      have n : d ≠ S.nextTask := fun e => by rw [e] at hy; rw [free.2.1] at hy; cases hy
      show (put _ _ d (S.tasks d)).bind _ = _
      simp [put, n, hy]) hj, on_is (List.cons_ne_nil _ _)]
    simp only [newRaw, upd_twice]
    have q1 : upd (S.raw P).threads i (some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w }) = (S.raw P).threads := by
      funext j; simp only [upd]; split
      · next e => subst e; exact (raw_at h).symm
      · rfl
    have q2 : upd (S.raw P).tasks S.nextTask (some x) = fun d => put S.nextTask x d (S.tasks d) := by funext d; simp only [upd, put]; rfl
    rw [q1, q2]; rfl
  have ns : (S.withNew x i c l' fs w).isSync S.nextTask = false := by
    unfold isSync; rw [tx]; simp only [Option.any_some]
    cases hd : x.kind with
    | sync => exact absurd hd hk
    | _ => simp
  obtain ⟨loc2, g2, wt, _⟩ := gN.hand ((S.withNew x i c l' fs w).none_ false) ns (late := false)
  have hn := none_is (s := S.withNew x i c l' fs w) false
  obtain ⟨j, md, step⟩ : ∃ j, ((S.withNew x i c l' fs w).hand ((S.withNew x i c l' fs w).none_ false) S.nextTask).made = (S.withNew x i c l' fs w).made + j ∧
      Official.enqueue (on ((S.withNew x i c l' fs w).raw P 0 none) i (.runs c l :: fs.filterMap LFr.abs) w none) i (.runs c l' :: fs.filterMap LFr.abs) S.nextTask =
        some (on (((S.withNew x i c l' fs w).hand ((S.withNew x i c l' fs w).none_ false) S.nextTask).raw P j none) i (.runs c l' :: fs.filterMap LFr.abs) w (some (.thread i))) := by
    cases hd : x.kind with
    | sync => exact absurd hd hk
    | queued p =>
      obtain ⟨j, _, md, _, st⟩ := enqueue_queued (P := P) (k := 0) (o := none) gN.toShape ln aside tx (.inl hf.dead) hd (late := false) (F0 := .runs c l :: fs.filterMap LFr.abs) (by simp)
        (.runs c l' :: fs.filterMap LFr.abs) ((S.withNew x i c l' fs w).none_ false) none hn
      exact ⟨j, md, by rw [Nat.zero_add] at st; exact st⟩
    | dedicated =>
      obtain ⟨hh, st⟩ := enqueue_dedicated (P := P) (k := 0) (o := none) (i := i) tx hf.dead hd (by rw [hf.code]; rfl) ne (F0 := .runs c l :: fs.filterMap LFr.abs) (by simp)
        (.runs c l' :: fs.filterMap LFr.abs) w ((S.withNew x i c l' fs w).none_ false) none (late := false)
      exact ⟨0, by rw [hh]; rfl, st⟩
  rw [works1_is]
  simp only [List.foldl_cons, List.foldl_nil]
  have mv : Official.moves P (S.raw P) (.thread i) = some (((S.withNew x i c l' fs w).hand ((S.withNew x i c l' fs w).none_ false) S.nextTask).raw P j none) := by
    rw [lean, e0, step]
    simp only [Option.bind_some, Official.unlock]
    have q : (((S.withNew x i c l' fs w).hand ((S.withNew x i c l' fs w).none_ false) S.nextTask).raw P j none).threads i = some { frames := .runs c l' :: fs.filterMap LFr.abs, worker := w } := by
      show (LSt.threads _ i).bind _ = _
      rw [hand_thread ne, ti]; simp [LSt.thread, LFr.abs]
    rw [on_is (List.cons_ne_nil _ _)]
    simp only [↓reduceIte, State.frees]
    have q2 : upd (((S.withNew x i c l' fs w).hand ((S.withNew x i c l' fs w).none_ false) S.nextTask).raw P j none).threads i (some { frames := .runs c l' :: fs.filterMap LFr.abs, worker := w }) =
        (((S.withNew x i c l' fs w).hand ((S.withNew x i c l' fs w).none_ false) S.nextTask).raw P j none).threads := by
      funext d; simp only [upd]; split
      · next e => subst e; exact q.symm
      · rfl
    rw [q2]; rfl
  refine By.trans (.one mv (.inr (st.quiet g.toShape line)) (g.calm i (by rw [show S.threads i = _ from h]; rfl))) ?_
  refine (drain _ _ (Nat.le_refl _) g2.toShape g2.toQueue ((hand_line _ _ _).trans ln) j).1 ?_
  have m1 := gN.made
  have m2 : (S.withNew x i c l' fs w).made = S.made := rfl
  omega

end Tasks.LSt

#print axioms Tasks.LSt.new_sync_done
#print axioms Tasks.LSt.new_limbo
#print axioms Tasks.LSt.new_followed
