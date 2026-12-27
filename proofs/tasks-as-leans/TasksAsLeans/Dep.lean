import TasksAsLeans.Quiet

/-!
# `Task.map` and `Task.bind` of a task without a value, and `IO.cancel`

The new task waits in the list of the one that it's for. Neither the queue nor the line has anything to do with it, unless that one is itself queued: then only
its list changes.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc loc' : Tid → Option Place}

/-- What official Lean's thread `i` is, with the line worked off. -/
theorem raw_at {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) :
    (s.raw P).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w } := by
  show (s.threads i).bind _ = _; rw [show s.threads i = _ from h]; simp [LSt.thread, LFr.abs]

/-- A thread that goes on in its own code changes no count. -/
theorem goes_thread {i : Thr} {c : Option Tid} {l l' : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) :
    ∃ h0, s.threads i = some h0 ∧ ((some ({ frames := .runs c l' :: fs, worker := w } : LTh L)).any (·.lends)).toNat = h0.lends.toNat + (([] : List Entry).filter (·.waits)).length ∧
      ((some ({ frames := .runs c l' :: fs, worker := w } : LTh L)).any (·.worker)).toNat + 0 + (([] : List Entry).filter (·.settle)).length = h0.worker.toNat ∧
      ((some ({ frames := .runs c l' :: fs, worker := w } : LTh L)).any fun y => y.worker && !y.lends).toNat + 0 + (([] : List Entry).filter (·.settle)).length + (([] : List Entry).filter (·.waits)).length = (h0.worker && !h0.lends).toNat :=
  ⟨_, h, by simp, by simp, by simp⟩

/-! ## `IO.cancel` -/

/-- `t` is canceled. -/
def cancels (t : Tid) : Tid → Option (Task L V) → Option (Task L V) := fun d y => if d = t then y.map fun y => { y with canceled := true } else y

theorem cancel_done (g : s.Inv P) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) {t : Tid} {k : L} {x : Task L V}
    (a : P.act l = .cancel t k) (hx : s.tasks t = some x) (hv : x.val = none) : Done P i s ((s.setTask t { x with canceled := true }).goes i (.runs c k :: fs)) := by
  have e1 : (s.setTask t { x with canceled := true }).goes i (.runs c k :: fs) = s.then_ (cancels t) i (some { frames := .runs c k :: fs, worker := w }) 0 0 := by
    unfold then_; rw [← goes_at1 h]
    simp only [setTask, List.append_nil, Nat.add_zero]
    congr 2; funext d
    simp only [upd, cancels]; split
    · next e => subst e; rw [hx]; rfl
    · rfl
  rw [e1]
  have same : ∀ d x, ∃ y, cancels (L := L) (V := V) t d (some x) = some y ∧ y.kind = x.kind ∧ y.dead = x.dead ∧ y.code = x.code ∧ y.val = x.val ∧ y.deps = x.deps ∧ y.promise = x.promise := fun d x => by
    unfold cancels; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have la : TLater s.tasks (fun d => cancels t d (s.tasks d)) none := fun u y hy => by
    obtain ⟨z, hz, k1, k2, k3, k4, _⟩ := same u y
    exact ⟨z, by dsimp only; rw [hy]; exact hz, k1, fun e => by rw [k4]; exact e, fun _ => ⟨k1, fun e => by rw [k4]; exact e, .inr ⟨k3, fun e => k2.trans e⟩⟩⟩
  have hid : s.Hides (cancels t) i (some { frames := .runs c k :: fs, worker := w }) [] 0 0 := ⟨goes_thread h, fun d _ => by unfold cancels; split <;> rfl,
    fun d _ y => by unfold cancels; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩, fun d y => by unfold cancels; split <;> rfl, fun d y hy _ => by unfold cancels; split <;> rfl, rfl⟩
  obtain ⟨loc0, g0⟩ := g.good
  have hl : s.locked.At i c l fs w := locked_thread g0 h
  have hxl : ∃ x', s.locked.tasks t = some x' ∧ x'.val = none ∧ bare x' = bare x := by
    have q := locked_keeps s t
    rw [hx] at q
    cases hy : s.locked.tasks t with
    | none => rw [hy] at q; cases q
    | some y => rw [hy] at q; simp only [Option.map_some, Option.some.injEq] at q; exact ⟨y, rfl, (congrArg Task.val q).trans hv, q⟩
  refine Hides.done g (fun loc gg => hid) (fun loc gg => ⟨loc, ?_⟩) (fun loc g' nx => ?_)
  · have at' : ∀ pl, (s.then_ (cancels t) i (some { frames := .runs c k :: fs, worker := w }) 0 0).at_ [] pl = s.at_ [] pl := fun pl => by
      rw [then_at]
      cases pl with
      | dep u =>
        show (cancels t u (s.tasks u)).elim [] _ = s.depsOf u
        unfold depsOf
        cases hu : s.tasks u with
        | none => unfold cancels; split <;> rfl
        | some y => obtain ⟨z, hz, _, _, _, _, k5, _⟩ := same u y; rw [hz]; exact k5
      | left j => dsimp only; split
                  · next e => subst e; simp only [at_, show s.threads j = _ from h]; rfl
                  · rfl
      | runs j => dsimp only; split
                  · next e => subst e; simp only [at_, show s.threads j = _ from h]; cases c <;> rfl
                  · rfl
      | _ => rfl
    refine gg.then_ h (fun _ => False) none ⟨fun pl t => by rw [at']; exact gg.mem pl t, fun pl => by rw [at']; exact gg.nodup pl⟩ la (fun _ e => by cases e)
      (fun d _ => ⟨rfl, by unfold cancels; split <;> rfl, fun y hy => ?_⟩) (fun _ e => e.elim) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ?_) ?_
    · obtain ⟨z, hz, _, k2, _, k4, k5, k6⟩ := same d y
      exact ⟨z, hz, k4, k6, fun _ e => k5.trans e, fun _ => .inr k2⟩
    · cases hy; exact gg.goesOn h la (fun _ _ => by simp) _
    · rw [(hid.sees gg).withTask]; exact gg.made
  · obtain ⟨x', hx', hv', _⟩ := hxl
    have la' : TLater s.locked.tasks (fun d => cancels t d (s.locked.tasks d)) none := fun u y hy => by
      obtain ⟨z, hz, k1, k2, k3, k4, _⟩ := same u y
      exact ⟨z, by dsimp only; rw [hy]; exact hz, k1, fun e => by rw [k4]; exact e, fun _ => ⟨k1, fun e => by rw [k4]; exact e, .inr ⟨k3, fun e => k2.trans e⟩⟩⟩
    rw [raw_at1 _ fun j y n hj => g'.sameThread la' (fun u y hy hv => by
      obtain ⟨z, hz, _, _, _, k4, _⟩ := same u y
      show (cancels t u (s.locked.tasks u)).bind _ = _
      rw [hy, hz]; exact k4) hj]
    have tx : (s.locked.raw P).tasks t = some x' := hx'
    simp only [Official.moves, Official.step, raw_at hl, Option.bind_eq_bind, Option.bind_some, a, tx, hv']
    simp only [State.goes, State.setTask, raw_at hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some, Option.isSome_none]
    have l0 : (s.locked.raw P).lock = none := rfl
    rw [l0]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    congr 2
    funext d
    show upd s.locked.tasks t _ d = cancels t d (s.locked.tasks d)
    simp only [upd, cancels]; split
    · next e => subst e; rw [hx']; simp [hv']
    · rfl

end Tasks.LSt

#print axioms Tasks.LSt.cancel_done
