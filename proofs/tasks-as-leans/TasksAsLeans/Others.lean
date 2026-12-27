import TasksAsLeans.Wear

/-!
# What a step of official Lean's leaves alone

`moves_others`: a thread that doesn't move is as before, but that it may have been told; tasks stay, with their kinds; and only a new worker's own step takes one
off `starting`, only his own off `back`, and only the worker who has the lock gives it back.
-/

namespace Tasks
variable {M L V : Type} {P : Prog M L V}

/-- `a'` is a later state, in which the thread `i` hasn't moved. -/
structure Frame1 (i : Thr) (a a' : State M L V) : Prop where
  thread : ∀ h, a.threads i = some h → ∃ b, a'.threads i = some { h with told := b } ∧ (b = h.told ∨ b = h.waits.isSome)
  task : ∀ t x, a.tasks t = some x → ∃ x', a'.tasks t = some x' ∧ x'.kind = x.kind ∧ x'.promise = x.promise
  starting : a.starting ≤ a'.starting
  back : a.back ≤ a'.back

namespace Frame1
variable {i j : Thr} {a a' a'' : State M L V}

theorem refl : Frame1 i a a := ⟨fun h hh => ⟨h.told, hh, .inl rfl⟩, fun _ x hx => ⟨x, hx, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem trans (g : Frame1 i a a') (k : Frame1 i a' a'') : Frame1 i a a'' := by
  refine ⟨fun h hh => ?_, fun t x hx => ?_, Nat.le_trans g.starting k.starting, Nat.le_trans g.back k.back⟩
  · obtain ⟨b, h1, q1⟩ := g.thread h hh
    obtain ⟨b', h2, q2⟩ := k.thread _ h1
    refine ⟨b', h2, ?_⟩
    rcases q2 with q2 | q2
    · rw [q2]; exact q1
    · exact .inr q2
  · obtain ⟨x1, h1, k1, p1⟩ := g.task t x hx
    obtain ⟨x2, h2, k2, p2⟩ := k.task t x1 h1
    exact ⟨x2, h2, k2.trans k1, p2.trans p1⟩

/-- Neither the threads nor the tasks change. -/
theorem same (h1 : a'.threads i = a.threads i) (h2 : a'.tasks = a.tasks) (h3 : a.starting ≤ a'.starting) (h4 : a.back ≤ a'.back) : Frame1 i a a' :=
  ⟨fun h hh => ⟨h.told, h1.trans hh, .inl rfl⟩, fun _ x hx => ⟨x, by rw [h2]; exact hx, rfl, rfl⟩, h3, h4⟩

theorem goes (n : j ≠ i) (fs : List (Frame L)) : Frame1 i a (a.goes j fs) := same (by simp [State.goes, upd, Ne.symm n]) rfl (Nat.le_refl _) (Nat.le_refl _)
theorem setThread (n : j ≠ i) (h : Thread L) : Frame1 i a (a.setThread j h) := same (by simp [State.setThread, upd, Ne.symm n]) rfl (Nat.le_refl _) (Nat.le_refl _)
theorem spawns : Frame1 i a a.spawns := by unfold State.spawns; split; exact refl; exact same rfl rfl (Nat.le_succ _) (Nat.le_refl _)
theorem setTask {t : Tid} {y : Task L V} (h : ∀ x, a.tasks t = some x → y.kind = x.kind ∧ y.promise = x.promise) : Frame1 i a (a.setTask t y) :=
  ⟨fun h hh => ⟨h.told, hh, .inl rfl⟩, fun d x hx => by
    simp only [State.setTask, upd]; split
    · next e => subst e; exact ⟨y, rfl, h x hx⟩
    · exact ⟨x, hx, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem begins {t : Tid} {l : L} (h : a.begins t = some (a', l)) : Frame1 i a a' := by
  simp only [State.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨f, c⟩, _, h⟩ := h
  cases h; exact setTask fun y hy => by rw [hx] at hy; cases hy; exact ⟨rfl, rfl⟩
theorem add {t : Tid} (n : t + 1 = i → a.threads i = none) (l : L) (w : Bool) : Frame1 i a (a.add t l w) :=
  ⟨fun h hh => ⟨h.told, by
    have : i ≠ t + 1 := fun e => by rw [n e.symm] at hh; cases hh
    simp only [State.add, upd, this, ↓reduceIte]; exact hh, .inl rfl⟩, fun _ x hx => ⟨x, hx, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem ownThread {t : Tid} (n : t + 1 = i → a.threads i = none) : Frame1 i a (a.ownThread t) :=
  ⟨fun h hh => ⟨h.told, by
    have : i ≠ t + 1 := fun e => by rw [n e.symm] at hh; cases hh
    simp only [State.ownThread, upd, this, ↓reduceIte]; exact hh, .inl rfl⟩, fun _ x hx => ⟨x, hx, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem tells : Frame1 i a a.tells := ⟨fun h hh => ⟨h.waits.isSome, by simp [State.tells, hh], .inr rfl⟩, fun _ x hx => ⟨x, hx, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem stores {t : Tid} {v : V} : Frame1 i a (a.stores t v).1 := by
  unfold State.stores
  cases hx : a.tasks t with
  | none => exact refl
  | some x =>
    have g : Frame1 i a (a.setTask t { x with val := some v, deps := [], code := none }) := setTask fun y hy => by rw [hx] at hy; cases hy; exact ⟨rfl, rfl⟩
    dsimp only
    split
    · refine g.trans ⟨fun h hh => ⟨h.told, hh, .inl rfl⟩, fun d y hy => ?_, Nat.le_refl _, Nat.le_refl _⟩
      simp only [hy, Option.map_some]; split <;> exact ⟨_, rfl, rfl, rfl⟩
    · exact g

theorem first_ {a a' : State M L V} {t : Tid} (h : a.first = some (t, a')) : ∃ q, a' = { a with queue := q } := by
  unfold State.first at h
  obtain ⟨p, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · cases h; exact ⟨_, rfl⟩

theorem enqueue {fs : List (Frame L)} {t : Tid} (n : j ≠ i) (c : t + 1 = j ∨ a.threads (t + 1) = none) (h : Official.enqueue a j fs t = some a') : Frame1 i a a' := by
  have c' : t + 1 = i → a.threads i = none := fun e => by rcases c with c | c; exact absurd (c.symm.trans e) n; rw [← e]; exact c
  unfold Official.enqueue at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  split at h
  · cases h; exact (same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i a (a.holds j)).trans (goes n fs)
  · split at h
    · cases h
      refine Frame1.trans ?_ (goes n fs)
      refine Frame1.trans (a' := (if decide (a.idle = 0) && decide (a.made < a.max + a.lent) then (a.push _ t).spawns else a.push _ t)) ?_ (same rfl rfl (Nat.le_refl _) (Nat.le_refl _))
      split
      · exact (same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i a (a.push _ t)).trans spawns
      · exact same rfl rfl (Nat.le_refl _) (Nat.le_refl _)
    · cases h
      refine Frame1.trans (a' := (a.holds j).goes j fs) ((same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i a (a.holds j)).trans (goes n fs)) (ownThread fun e => ?_)
      simp only [State.goes, State.holds, upd, Ne.symm n, ↓reduceIte]; exact c' e
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨b, l⟩, hb, h⟩ := h
      cases h
      exact (begins hb).trans ((same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i b b.frees).trans (goes n _))

theorem finish (n : j ≠ i) (fs : List (Frame L)) : Frame1 i a (Official.finish a j fs) := by
  unfold Official.finish
  split
  · exact (goes n []).trans (same rfl rfl (Nat.le_refl _) (Nat.le_refl _))
  · exact (goes n _).trans (same rfl rfl (Nat.le_refl _) (Nat.le_refl _))
  · exact (goes n _).trans (same rfl rfl (Nat.le_refl _) (Nat.le_refl _))

theorem unlock : Frame1 i a (Official.unlock a j) := by unfold Official.unlock; split; exact same rfl rfl (Nat.le_refl _) (Nat.le_refl _); exact refl

theorem handsOne {fs : List (Frame L)} {t : Tid} (n : j ≠ i) (c : t + 1 = j ∨ a.threads (t + 1) = none) (h : Official.handsOne a j fs t = some a') : Frame1 i a a' := by
  unfold Official.handsOne at h
  split at h
  · cases h; exact (same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i a (a.holds j)).trans (goes n fs)
  · exact enqueue n c h

/-- A value is stored, and the thread goes on with the lock. -/
theorem stored {t : Tid} {v : V} (n : j ≠ i) (fs : List (Frame L)) : Frame1 i a (((a.stores t v).1.holds j).goes j fs) :=
  (stores (t := t) (v := v)).trans ((same (a := (a.stores t v).1) (a' := (a.stores t v).1.holds j) rfl rfl (Nat.le_refl _) (Nat.le_refl _)).trans (goes n fs))

theorem mem_ (m : M) : Frame1 i a { a with mem := m } := same rfl rfl (Nat.le_refl _) (Nat.le_refl _)

/-- A new task, with its number. -/
theorem new_ {x : Task L V} (h : a.tasks a.nextTask = none) : Frame1 i a (({ a with nextTask := a.nextTask + 1 } : State M L V).setTask a.nextTask x) :=
  (same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i a { a with nextTask := a.nextTask + 1 }).trans (setTask fun y hy => by rw [show ({ a with nextTask := a.nextTask + 1 } : State M L V).tasks = a.tasks from rfl, h] at hy; cases hy)

theorem addDep {fs : List (Frame L)} {t1 t2 : Tid} (n : j ≠ i) (c : t2 + 1 = j ∨ a.threads (t2 + 1) = none) (h : Official.addDep a j fs t1 t2 = some a') : Frame1 i a a' := by
  unfold Official.addDep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    cases h; exact (enqueue n c hb).trans unlock
  · cases h
    exact (setTask fun y hy => by rw [hx] at hy; cases hy; exact ⟨rfl, rfl⟩).trans (goes n fs)

end Frame1

open Frame1 in
/-- **What a step of `w`'s leaves alone in a thread that isn't `w`.** -/
theorem moves_others {a a' : State M L V} {w : Official.Who} {i : Thr} (e : Official.moves P a w = some a') (n : w ≠ .thread i) (k : Calm P a w) :
    (∀ h, a.threads i = some h → ∃ b, a'.threads i = some { h with told := b } ∧ (b = h.told ∨ b = h.waits.isSome)) ∧
      (∀ t x, a.tasks t = some x → ∃ x', a'.tasks t = some x' ∧ x'.kind = x.kind ∧ x'.promise = x.promise) ∧ (w ≠ .new → a.starting ≤ a'.starting) ∧ (w ≠ .back → a.back ≤ a'.back) := by
  have ok : Frame1 i a a' → _ := fun g => (⟨g.thread, g.task, fun _ => g.starting, fun _ => g.back⟩ : (∀ h, a.threads i = some h → ∃ b, a'.threads i = some { h with told := b } ∧ (b = h.told ∨ b = h.waits.isSome)) ∧
      (∀ t x, a.tasks t = some x → ∃ x', a'.tasks t = some x' ∧ x'.kind = x.kind ∧ x'.promise = x.promise) ∧ (w ≠ .new → a.starting ≤ a'.starting) ∧ (w ≠ .back → a.back ≤ a'.back))
  cases w with
  | thread j =>
    have n : j ≠ i := fun e => n (by rw [e])
    refine ok ?_
    simp only [Official.moves] at e
    unfold Official.step at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨h, hj, e⟩ := e
    cases hw : h.waits with
    | some ts =>
      simp only [hw] at e
      split at e
      · cases e
      · split at e
        · cases e; exact Frame1.setThread n _
        · split at e
          · cases e; exact Frame1.goes n _
          · cases e; exact Frame1.goes n _
          · cases e
        · cases e
    | none =>
      have k := k.2 h hj hw
      simp only [hw] at e
      split at e
      · cases e
      · next t rest fs hf =>
        rw [hf] at k
        split at e
        · cases e
        · exact Frame1.handsOne n k e
      · split at e
        · cases e
        · cases e; exact Frame1.tells.trans (Frame1.finish n _)
      · split at e
        · cases e
        · simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · cases e; exact Frame1.finish n _
          · cases e; exact (Frame1.setTask fun y hy => by rw [hx] at hy; cases hy; exact ⟨rfl, rfl⟩).trans (Frame1.goes n _)
      · next t t1 fs hf =>
        rw [hf] at k
        split at e
        · cases e
        · simp only [Option.bind_eq_some_iff] at e
          obtain ⟨y, hy, e⟩ := e
          have bk : ∀ b : State M L V, Frame1 i a b → ∀ q : Bool, Frame1 i a (Official.unlock { b with back := if q then b.back + 1 else b.back } j) := fun b g q =>
            (g.trans (a'' := { b with back := if q then b.back + 1 else b.back }) (Frame1.same rfl rfl (Nat.le_refl _) (by cases q; exact Nat.le_refl _; exact Nat.le_succ _))).trans Frame1.unlock
          cases hv : y.val with
          | none =>
            simp only [hv, Option.isNone_none, ↓reduceIte, Option.bind_some] at e
            cases e
            refine bk _ ((Frame1.setTask fun z hz => ?_).trans (Frame1.goes n fs)) _
            rw [hy] at hz; cases hz; exact ⟨rfl, rfl⟩
          | some v =>
            simp only [hv, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at e
            obtain ⟨b, hb, e⟩ := e
            cases e
            exact bk _ (Frame1.enqueue n k hb) _
      · split at e
        · cases e
        · simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, _, e⟩ := e
          split at e
          · cases e; exact Frame1.finish n _
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨⟨b, l⟩, hb, e⟩ := e
            cases e; exact (Frame1.begins hb).trans (Frame1.goes n _)
      · next c l fs hf =>
        rw [hf] at k
        cases ac : P.act l <;> simp only [ac] at e k
        case mem f =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨⟨m, l'⟩, _, e⟩ := e
          cases e; exact (Frame1.mem_ m).trans (Frame1.goes n _)
        case spawn kind code k' =>
          split at e
          · cases e
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨b, hb, e⟩ := e
            cases e
            exact ((Frame1.new_ k.1).trans (Frame1.enqueue n (.inr k.2) hb)).trans Frame1.unlock
        case dep t1 kind code k' =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, _, e⟩ := e
          split at e
          · cases e
          · exact (Frame1.new_ k.1).trans (Frame1.addDep n (.inr k.2) e)
        case promise k' => cases e; exact (Frame1.new_ k.1).trans (Frame1.goes n _)
        case resolve t v k' =>
          split at e
          · cases e
          · split at e
            · cases e; exact Frame1.goes n _
            · split at e
              · cases e
              · cases e; exact Frame1.stored n _
        case peek t k' => cases e; exact Frame1.goes n _
        case wait t k' =>
          split at e
          · cases e; exact Frame1.goes n _
          · split at e
            · cases e
            · cases e
              have w1 : ∀ q : Bool, ∀ b : State M L V, Frame1 i a b → Frame1 i a (if q then b.spawns else b) := fun q b g => by cases q; exact g; exact g.trans Frame1.spawns
              exact w1 _ _ (Frame1.setThread n _)
        case waitAny ts k' =>
          split at e
          · cases e; exact Frame1.goes n _
          · split at e
            · cases e
            · cases e; exact Frame1.setThread n _
        case phase t k' =>
          split at e
          · cases e
          · split at e
            · cases e; exact Frame1.goes n _
            · split at e
              · cases e
              · cases e; exact Frame1.goes n _
        case cancel t k' =>
          split at e
          · cases e
          · next x hx =>
            split at e
            · cases e; exact Frame1.goes n _
            · split at e
              · cases e
              · cases e; exact (Frame1.setTask fun y hy => by rw [hx] at hy; cases hy; exact ⟨rfl, rfl⟩).trans (Frame1.goes n _)
        case canceled k' => cases e; exact Frame1.goes n _
        case drop t k' =>
          split at e
          · cases e
          · next x hx =>
            split at e
            · cases e
            · split at e
              · cases e; exact Frame1.goes n _
              · cases e
                refine Frame1.trans ?_ (Frame1.goes n _)
                refine (Frame1.setTask (t := t) (y := { x with dead := true, canceled := true, code := none, deps := [] }) fun y hy => by rw [hx] at hy; cases hy; exact ⟨rfl, rfl⟩).trans ⟨fun h hh => ⟨h.told, hh, .inl rfl⟩, fun d y hy => ?_, Nat.le_refl _, Nat.le_refl _⟩
                simp only [hy, Option.map_some]; split <;> exact ⟨_, rfl, rfl, rfl⟩
        case ret v =>
          split at e
          · cases e; exact Frame1.goes n _
          · split at e
            · cases e
            · split at e
              · cases e; exact Frame1.finish n _
              · cases e; exact Frame1.stored n _
        case retTask t1 =>
          split at e
          · cases e
          · split at e
            · cases e
            · split at e
              · cases e; exact Frame1.finish n _
              · cases e; exact Frame1.stored n _
          · cases e; exact Frame1.goes n _
        case shut k' =>
          split at e
          · cases e
          · cases e; exact (Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i a { a with shut := true }).trans (Frame1.goes n _)
        case join k' =>
          split at e
          · cases e; exact Frame1.goes n _
          · cases e
  | looker =>
    refine ok ?_
    simp only [Official.moves] at e
    unfold Official.looks at e
    split at e
    · cases e
    · split at e
      · cases e; exact Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _)
      · split at e
        · cases e
          have : Frame1 i a a.leaves := by unfold State.leaves; split <;> exact Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _)
          exact this.trans (Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _))
        · next t b hf =>
          obtain ⟨q, rfl⟩ := Frame1.first_ hf
          split at e
          · cases e; exact Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _)
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
            obtain ⟨⟨b, l⟩, hb, e⟩ := e
            cases e
            have tb : b.threads = a.threads := by
              simp only [State.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
              obtain ⟨_, _, ⟨_, _⟩, _, hb⟩ := hb; cases hb; rfl
            refine Frame1.trans (a' := b.add t l true) (((Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _) : Frame1 i a { a with queue := q }).trans (Frame1.begins hb)).trans (Frame1.add (fun e => ?_) l true)) (Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _))
            rw [tb, ← e]; exact k t _ hf
  | idle =>
    refine ok ?_
    simp only [Official.moves] at e
    unfold Official.comes at e
    split at e
    · cases e; exact Frame1.same rfl rfl (Nat.le_refl _) (Nat.le_refl _)
    · cases e
  | new =>
    simp only [Official.moves] at e
    unfold Official.arrives at e
    split at e
    · cases e; exact ⟨fun h hh => ⟨h.told, hh, .inl rfl⟩, fun _ x hx => ⟨x, hx, rfl, rfl⟩, fun n => absurd rfl n, fun _ => Nat.le_refl _⟩
    · cases e
  | back =>
    simp only [Official.moves] at e
    unfold Official.returns at e
    split at e
    · cases e; exact ⟨fun h hh => ⟨h.told, hh, .inl rfl⟩, fun _ x hx => ⟨x, hx, rfl, rfl⟩, fun _ => Nat.le_refl _, fun n => absurd rfl n⟩
    · cases e

end Tasks

#print axioms Tasks.moves_others
