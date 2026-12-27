import TasksAsLeans.Late

/-! # A `bind` waits: its task goes into the inner one's list -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L} {l : L} {w : Bool}
  {fs : List (LFr L)} {t t1 : Tid} {x y : Task L V}

def adds1 (t t1 : Tid) : Tid → Option (Task L V) → Option (Task L V) := fun d y => if d = t1 then y.map fun y => { y with deps := t :: y.deps } else y

theorem adds_waits (g : s.Inv P) (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .adds t t1 :: fs)
    (hy : s.tasks t1 = some y) (hv : y.val = none) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  have top := gg.onTop hi hw hf (.inr rfl)
  obtain ⟨n1, n2, n3⟩ := top.waits
  have nt : ¬ s.Has t := fun h => by rcases gg.has_loc h with ⟨p, q⟩ | q <;> rw [top.place] at q <;> cases q
  have ne : fs.isEmpty = true ∨ fs.isEmpty = false := by cases fs.isEmpty <;> simp
  -- slean's next state
  have e1 : ({ (s.setTask t1 { y with deps := t :: y.deps }).goes i fs with back := if (fs.isEmpty && h0.worker) = true then s.back + 1 else s.back } : LSt M L V) =
      s.then_ (adds1 t t1) i (restOf fs h0.worker) 0 (fs.isEmpty && h0.worker).toNat := by
    simp only [LSt.goes, goesAs, isWorker, setTask, hi, then_, tr, id, List.append_nil, Nat.add_zero, Option.any_some]
    have tq : upd s.tasks t1 (some { y with deps := t :: y.deps }) = fun d => adds1 t t1 d (s.tasks d) := by
      funext d; simp only [upd, adds1]; split
      · next e => subst e; rw [hy]; rfl
      · rfl
    have bq : (if (fs.isEmpty && h0.worker) = true then s.back + 1 else s.back) = s.back + (fs.isEmpty && h0.worker).toNat := by cases (fs.isEmpty && h0.worker) <;> rfl
    rw [tq, bq]
    congr 1
  refine ⟨s.then_ (adds1 t t1) i (restOf fs h0.worker) 0 (fs.isEmpty && h0.worker).toNat, ?_, ?_⟩
  · rw [← e1]
    unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hy, hv, Option.isNone_none]
    rfl
  have same : ∀ d (z : Task L V), ∃ z', adds1 t t1 d (some z) = some z' ∧ z'.kind = z.kind ∧ z'.dead = z.dead ∧ z'.code = z.code ∧ z'.val = z.val ∧ z'.promise = z.promise ∧ (d ≠ t1 → z'.deps = z.deps) := fun d z => by
    unfold adds1; split
    · next e => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun n => absurd e n⟩
    · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have la : ∀ T : Table L V, TLater T (fun d => adds1 t t1 d (T d)) none := fun T u z hz => by
    obtain ⟨z', hz', k1, k2, k3, k4, _⟩ := same u z
    exact ⟨z', by dsimp only; rw [hz]; exact hz', k1, fun e => by rw [k4]; exact e, fun _ => ⟨k1, fun e => by rw [k4]; exact e, .inr ⟨k3, fun e => k2.trans e⟩⟩⟩
  have wn : ((restOf fs h0.worker).any (·.worker)).toNat + (fs.isEmpty && h0.worker).toNat = h0.worker.toNat := by cases fs <;> cases h0.worker <;> rfl
  have hid : ∀ loc, s.GoodAt P [] loc → s.Hides (adds1 t t1) i (restOf fs h0.worker) [] 0 (fs.isEmpty && h0.worker).toNat := fun loc gg => by
    refine ⟨⟨h0, hi, ?_, ?_, ?_⟩, fun d a => ?_, fun d a z => ?_, fun d z => ?_, fun d z hz _ => ?_, rfl⟩
    · rw [n1]; cases fs <;> rfl
    · exact wn
    · rw [n1]; cases fs <;> cases h0.worker <;> rfl
    · unfold adds1; split <;> rfl
    · unfold adds1; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    · unfold adds1; split <;> rfl
    · obtain ⟨z', hz', _, _, _, k4, _⟩ := same d z; rw [hz']; exact k4
  have hi2 := locked_thread gg hi
  have kp := locked_keeps s
  obtain ⟨y2, hy2, hv2⟩ : ∃ y2, s.locked.tasks t1 = some y2 ∧ y2.val = none := by
    have q := kp t1
    rw [hy] at q
    cases h : s.locked.tasks t1 with
    | none => rw [h] at q; cases q
    | some z => rw [h] at q; simp only [Option.map_some, Option.some.injEq] at q; exact ⟨z, rfl, (congrArg Task.val q).trans hv⟩
  refine Hides.done g hid (fun loc gg => ⟨upd loc t (some (.dep t1)), ?_⟩) (fun loc g' nx => ?_)
  · -- the invariant: `t` is in the inner task's list now
    have top := gg.onTop hi hw hf (.inr rfl)
    have pm := placed_move (a := s.at_ []) (a' := (s.then_ (adds1 t t1) i (restOf fs h0.worker) 0 (fs.isEmpty && h0.worker).toNat).at_ []) gg.mem gg.nodup (t := t) (src := .runs i) (to := .dep t1) (by simp)
      ⟨[], running fs, by simp [at_, hi, hf, running], by rw [then_at]; simp only [↓reduceIte, List.nil_append]; exact restOf_elim fs _ running rfl⟩
      ⟨[], s.depsOf t1, by simp [at_], by rw [then_at]; show (adds1 t t1 t1 (s.tasks t1)).elim [] _ = _; simp [adds1, hy, depsOf]⟩ fun pl m1 m2 => by
        rw [then_at]
        cases pl with
        | dep u =>
          have nu : u ≠ t1 := fun e => m2 (e ▸ rfl)
          show (adds1 t t1 u (s.tasks u)).elim [] _ = s.depsOf u
          simp only [adds1, nu, ↓reduceIte, depsOf]
        | left j => dsimp only; split
                    · next e => subst e; simp only [at_, hi, Option.elim_some, hf]; exact restOf_elim fs _ leftOver rfl
                    · rfl
        | runs j => dsimp only; split
                    · next e => exact absurd (e ▸ rfl) m1
                    · rfl
        | _ => rfl
    obtain ⟨x, hx, xv, xp, _⟩ := gg.task t _ top.place
    have xc : x.dead = true ∨ ∃ c, x.code = some (some t1, c) := by
      have bg := (gg.thread i _ hi).begun; rw [hf] at bg
      obtain ⟨⟨z, hz, q⟩, _⟩ := bg; rw [hx] at hz; cases hz; exact q
    have mt : ∃ z, adds1 t t1 t (s.tasks t) = some z ∧ z.val = none ∧ z.promise = false ∧ z.dead = x.dead ∧ z.code = x.code := by
      rw [hx]; obtain ⟨z, hz, _, k2, k3, k4, k5, _⟩ := same t x; exact ⟨z, hz, k4.trans xv, k5.trans xp, k2, k3⟩
    have o1 : (s.then_ (adds1 t t1) i (restOf fs h0.worker) 0 (fs.isEmpty && h0.worker).toNat).threads (t + 1) = none := by
      rcases top.mine with ⟨sy, _⟩ | ⟨rfl, e⟩
      · -- a `sync` one has no thread of its own
        cases hq : s.threads (t + 1) with
        | none =>
          by_cases e : t + 1 = i
          · rw [e, hi] at hq; cases hq
          · rw [then_other e]; exact hq
        | some z => have := (gg.thread _ _ hq).plain (by simp); simp only [Nat.add_sub_cancel] at this; rw [sy] at this; cases this
      · rw [← e, then_own]; rfl
    refine gg.then_ hi (fun d => d = t) none pm (la _) (fun _ e => by cases e) (fun d n => ⟨by simp [upd, n], by unfold adds1; split <;> rfl, fun z hz => ?_⟩) (fun d e => ?_)
      (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun z hz => ?_) ?_
    · obtain ⟨z', hz', _, k2, _, k4, k5, k6⟩ := same d z
      refine ⟨z', hz', k4, k5, fun hs e => ?_, fun _ => .inr k2⟩
      have n1 : d ≠ t1 := fun e => by subst e; rw [hy] at hz; cases hz; rw [hv] at hs; cases hs
      rw [k6 n1]; exact e
    · subst e
      obtain ⟨z, hz, k1, k2, k3, k4⟩ := mt
      refine ⟨(gg.there d).mp (by simp [hx]), z, hz, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun pl e => ?_, fun _ _ _ => o1⟩
      · rw [k1] at e; cases e
      · rw [k2] at e; cases e
      · rw [k4]; exact gg.dead d x hx (k3 ▸ e)
      · simp [upd] at e
      · simp only [upd, ↓reduceIte, Option.some.injEq] at e; subst e
        refine ⟨k1, k2, ?_⟩
        rcases xc with q | ⟨c, q⟩
        · exact .inl (k3.trans q)
        · exact .inr ⟨c, k4.trans q⟩
    · obtain ⟨nf, rfl⟩ := restOf_some hz
      refine ⟨nf, (la _).stack top.stack, fun f hf' => top.calm f (List.mem_of_mem_tail hf'), (calm_running top.calm).mpr fun u hu => (la _).noCode (by simp) (top.begun u hu), ?_, ⟨rfl, rfl, rfl⟩, fun z => ?_⟩
      · refine (gg.thread i _ hi).worker.trans ?_
        by_cases z : i = 0
        · subst z; rfl
        · rw [show Table.pool (fun d => adds1 t t1 d (s.tasks d)) (some (i - 1)) = Table.pool s.tasks (some (i - 1)) from (la _).pool fun u hu => by cases hu; exact gg.its hi z]
      · have q := (gg.thread i _ hi).plain z
        show (adds1 t t1 (i - 1) (s.tasks (i - 1))).any _ = false
        cases hu : s.tasks (i - 1) with
        | none => unfold adds1; split <;> rfl
        | some z => obtain ⟨z', hz', k1, _⟩ := same (i - 1) z; rw [hz']; rw [hu] at q; simpa [k1] using q
    · rw [((hid loc gg).sees gg).withTask]; exact gg.made
  · -- official Lean's step
    rw [raw_at1 _ fun j z n hj => g'.sameThread (la _) (fun u z hz hv => by
      obtain ⟨z', hz', _, _, _, k4, _⟩ := same u z
      show (adds1 t t1 u (s.locked.tasks u)).bind _ = _
      rw [hz, hz']; exact k4) hj]
    have at_ := frame_raw (P := P) hi2 hw hf (F := .adds t t1) rfl
    have l0 : (s.locked.raw P).lock = none := rfl
    have tq : (s.locked.raw P).tasks = s.locked.tasks := rfl
    have em := abs_isEmpty top.stack
    have th : ∀ S : LSt M L V, (restOf fs h0.worker).bind (S.thread P) = if (fs.filterMap LFr.abs).isEmpty then none else some { frames := fs.filterMap LFr.abs, worker := h0.worker } := fun S => by
      rw [em]; unfold restOf
      cases hq : fs.isEmpty with
      | true => rfl
      | false => rw [hq] at em; simp [LSt.thread, em]
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, tq, hy2, hv2, Option.isNone_none]
    have tab : ∀ z : Task L V, z = { y2 with deps := t :: y2.deps } → upd s.locked.tasks t1 (some z) = fun d => adds1 t t1 d (s.locked.tasks d) := fun z e => by
      subst e; funext d; simp only [upd, adds1]; split
      · next e => subst e; rw [hy2]; rfl
      · rfl
    simp only [Official.unlock, State.goes, State.setTask, at_, Option.any_some, l0, tq, th, em, reduceCtorEq, ↓reduceIte]
    have bq : (if (fs.isEmpty && h0.worker) = true then (s.locked.raw P).back + 1 else (s.locked.raw P).back) = s.locked.back + (fs.isEmpty && h0.worker).toNat := by
      cases (fs.isEmpty && h0.worker) <;> rfl
    rw [bq]
    let F : Table L V → Option (State M L V) := fun T => some { s.locked.raw P with tasks := T, back := s.locked.back + (fs.isEmpty && h0.worker).toNat, threads := upd (s.locked.raw P).threads i (if fs.isEmpty = true then none else some { frames := fs.filterMap LFr.abs, worker := h0.worker }) }
    exact congrArg F (tab _ (by rw [← hv2]))

end Tasks.LSt

#print axioms Tasks.LSt.adds_waits
