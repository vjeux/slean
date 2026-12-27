import TasksAsLeans.Ending

/-!
# A `bind` whose inner task isn't done

`run_task`: it has looked (`.looked`), its closure is the rest now (`.adds`), and then it's in the inner task's list, or can run if that has ended meanwhile.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {h0 : LTh L} {l : L} {w : Bool}
  {fs : List (LFr L)} {t t1 : Tid} {x y : Task L V}

/-- What's known of a thread with one of these frames. -/
structure OnTop (s : LSt M L V) (i : Thr) (h0 : LTh L) (t : Tid) (fs : List (LFr L)) (loc : Tid → Option Place) : Prop where
  place : loc t = some (.runs i)
  stack : Stack s.tasks i fs
  calm : ∀ f ∈ fs, f.calm = true
  begun : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none
  notIn : t ∉ running fs
  waits : h0.lends = false ∧ h0.told = false ∧ h0.asked = false
  /-- With nothing below the thread is its own, or it's a `sync` one on a thread with something below. -/
  mine : ((s.tasks t).any (·.kind == .sync) = true ∧ fs ≠ []) ∨ (fs = [] ∧ i = t + 1)

theorem GoodAt.onTop (g : s.GoodAt P [] loc) (hi : s.threads i = some h0) (hw : h0.waits = none) {f : LFr L} (hf : h0.frames = f :: fs) (ff : (∃ l, f = .looked t t1 l) ∨ f = .adds t t1) : s.OnTop i h0 t fs loc := by
  have ok := g.thread i h0 hi
  have ru : running h0.frames = t :: running fs := by rw [hf]; rcases ff with ⟨l, rfl⟩ | rfl <;> rfl
  have st := ok.stack; have cal := ok.calm; have bg := ok.begun
  have w := ok.waits
  unfold WaitsOk at w; rw [hw] at w
  have nd : (t :: running fs).Nodup := by have := g.nodup (.runs i); simp only [at_, hi, Option.elim_some, ru] at this; exact this
  rw [hf] at st cal bg
  have st' : (((s.tasks t).any (·.kind == .sync) = true ∧ fs ≠ []) ∨ (fs = [] ∧ i = t + 1)) ∧ Stack s.tasks i fs := by rcases ff with ⟨l, rfl⟩ | rfl <;> exact st
  have bg' : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none := by
    rcases ff with ⟨l, rfl⟩ | rfl
    · exact fun u hu => bg u (List.mem_cons_of_mem _ hu)
    · exact bg.2
  exact ⟨g.runs_there hi (by rw [ru]; exact List.mem_cons_self ..), st'.2, cal, bg', (List.nodup_cons.mp nd).1, w, st'.1⟩

/-- A thread's state between holds, by its frames alone. -/
theorem plain_thread (hw : h0.waits = none) (ww : h0.lends = false ∧ h0.told = false ∧ h0.asked = false) (hr : h0.ready = true) : h0 = { frames := h0.frames, worker := h0.worker } := by
  cases h0; simp only at hw ww hr ⊢; obtain ⟨a, b, c⟩ := ww; subst hw a b c hr; rfl

/-- What official Lean's state shows of such a thread. -/
theorem frame_raw {f : LFr L} {F : Frame L} (hi : S.threads i = some h0) (hw : h0.waits = none) (hf : h0.frames = f :: fs) (hF : f.abs = some F) :
    (S.raw P).threads i = some { frames := F :: fs.filterMap LFr.abs, worker := h0.worker } := by
  show (S.threads i).bind _ = _
  rw [hi]; simp [LSt.thread, hf, hF, hw]

/-! ## It has looked, and lives -/

/-- The rest of the `bind`. -/
def restCode (P : Prog M L V) (t1 : Tid) (l : L) : Option (Option Tid × (Option V → L)) := some (some t1, fun v => match v with | some v => P.give v | none => l)

def rests1 (P : Prog M L V) (t t1 : Tid) (l : L) : Tid → Option (Task L V) → Option (Task L V) := fun d y => if d = t then y.map fun y => { y with code := restCode P t1 l } else y

theorem looked_alive (g : s.Inv P) (hi : s.threads i = some h0) (hr : h0.ready = true) (hw : h0.waits = none) (hf : h0.frames = .looked t t1 l :: fs)
    (hx : s.tasks t = some x) (alive : x.dead = false) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  have top := gg.onTop hi hw hf (.inl ⟨l, rfl⟩)
  obtain ⟨x', hx', hv, hp, _⟩ := gg.task t _ top.place
  rw [hx] at hx'; cases hx'
  have hc : x.code = none := by
    have bg := ok.begun; rw [hf] at bg
    obtain ⟨y, hy, hc⟩ := bg t (List.mem_cons_self ..); rw [hx] at hy; cases hy; exact hc
  have hh := plain_thread hw top.waits hr
  have nt : ¬ s.Has t := fun h => by rcases gg.has_loc h with ⟨p, q⟩ | q <;> rw [top.place] at q <;> cases q
  have e1 : (s.setTask t { x with code := restCode P t1 l }).goes i (.adds t t1 :: fs) = s.then_ (rests1 P t t1 l) i (some { frames := .adds t t1 :: fs, worker := h0.worker }) 0 0 := by
    simp only [LSt.goes, goesAs, isWorker, setTask, hi, then_, tr, id, List.append_nil, Nat.add_zero, Option.any_some]
    congr 1
    · funext d; simp only [upd, rests1]; split
      · next e => subst e; rw [hx]; rfl
      · rfl
  refine ⟨s.then_ (rests1 P t t1 l) i (some { frames := .adds t t1 :: fs, worker := h0.worker }) 0 0, ?_, ?_⟩
  · rw [← e1]
    unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hx, alive]
    rfl
  obtain ⟨n1, n2, n3⟩ := top.waits
  have wok := ok.worker
  have same : ∀ d y, ∃ z, rests1 P t t1 l d (some y) = some z ∧ z.kind = y.kind ∧ z.dead = y.dead ∧ z.val = y.val ∧ z.deps = y.deps ∧ z.promise = y.promise ∧ (d ≠ t → z = y) := fun d y => by
    unfold rests1; split
    · next e => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun n => absurd e n⟩
    · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have la : ∀ T : Table L V, TLater T (fun d => rests1 P t t1 l d (T d)) (some t) := fun T u y hy => by
    obtain ⟨z, hz, k1, k2, k3, k4, k5, k6⟩ := same u y
    refine ⟨z, by dsimp only; rw [hy]; exact hz, k1, fun e => by rw [k3]; exact e, fun n => ?_⟩
    rw [k6 fun e => n (congrArg some e)]; exact .refl y
  have hid : ∀ loc, s.GoodAt P [] loc → s.Hides (rests1 P t t1 l) i (some { frames := .adds t t1 :: fs, worker := h0.worker }) [] 0 0 := fun loc gg => by
    refine ⟨⟨h0, hi, by simp [n1], by simp, by simp [n1]⟩, fun d a => ?_, fun d a y => ?_, fun d y => ?_, fun d y hy hv => ?_, rfl⟩
    · have n : d ≠ t := fun e => nt (e ▸ a); simp [rests1, n]
    · have n : d ≠ t := fun e => nt (e ▸ a); exact ⟨y, by simp [rests1, n], rfl, rfl, rfl, by simp [rests1, n]⟩
    · unfold rests1; split <;> rfl
    · obtain ⟨z, hz, _, _, k3, _⟩ := same d y; rw [hz]; exact k3
  have hx2 := locked_begun s hx hc
  have hi2 := locked_thread gg hi
  refine Hides.done g hid (fun loc gg => ⟨loc, ?_⟩) (fun loc g' nx => ?_)
  · have top := gg.onTop hi hw hf (.inl ⟨l, rfl⟩)
    have at' : ∀ pl, (s.then_ (rests1 P t t1 l) i (some { frames := .adds t t1 :: fs, worker := h0.worker }) 0 0).at_ [] pl = s.at_ [] pl := fun pl => by
      rw [then_at]
      cases pl with
      | dep u =>
        show (rests1 P t t1 l u (s.tasks u)).elim [] _ = s.depsOf u
        unfold depsOf
        cases hu : s.tasks u with
        | none => unfold rests1; split <;> rfl
        | some y => obtain ⟨z, hz, _, _, _, k4, _⟩ := same u y; rw [hz]; exact k4
      | left j => dsimp only; split
                  · next e => subst e; simp only [at_, hi, Option.elim_some, hf]; rfl
                  · rfl
      | runs j => dsimp only; split
                  · next e => subst e; simp only [at_, hi, Option.elim_some, hf]; rfl
                  · rfl
      | _ => rfl
    have tt : rests1 P t t1 l t (s.tasks t) = some { x with code := restCode P t1 l } := by simp [rests1, hx]
    refine gg.then_ hi (· = t) (some t) ⟨fun pl t => by rw [at']; exact gg.mem pl t, fun pl => by rw [at']; exact gg.nodup pl⟩ (la _)
      (fun u e => ⟨Option.some.inj e, fun j hj => by cases e; rw [top.place] at hj; cases hj; rfl⟩) (fun d n => ⟨rfl, by simp [rests1, n], fun y hy => ⟨y, by simp [rests1, n], rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩)
      (fun d e => ?_) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ?_) ?_
    · subst e
      refine ⟨(gg.there d).mp (by simp [hx]), _, tt, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun pl e => ?_, fun pl e n => ?_⟩
      · have e' : x.val.isSome = true := e; rw [hv] at e'; cases e'
      · have e' : x.promise = true := e; rw [hp] at e'; cases e'
      · have e' : x.dead = true := e; rw [alive] at e'; cases e'
      · rw [top.place] at e; cases e
      · rw [top.place] at e; cases e; exact ⟨hv, hp, trivial⟩
      · rw [top.place] at e; cases e
        have n' : i ≠ d + 1 := fun e => n (by rw [e])
        rw [then_other (Ne.symm n')]; exact gg.own d _ top.place n
    · cases hy
      have k : ∀ u, (s.tasks u).any (·.kind == .sync) = (rests1 P t t1 l u (s.tasks u)).any (·.kind == .sync) := fun u => by
        cases hu : s.tasks u with
        | none => unfold rests1; split <;> rfl
        | some y => obtain ⟨z, hz, k1, _⟩ := same u y; rw [hz]; simp [k1]
      refine ⟨by simp, ⟨?_, (la _).stack top.stack⟩, top.calm, ⟨⟨_, tt, .inr ⟨_, rfl⟩⟩, fun u hu => ?_⟩, ?_, ⟨rfl, rfl, rfl⟩, fun z => ?_⟩
      · have := top.mine; rw [k t] at this; exact this
      · have n : u ≠ t := fun e => top.notIn (e ▸ hu)
        obtain ⟨y, hy, hc'⟩ := top.begun u hu
        exact ⟨y, by simp [rests1, n, hy], hc'⟩
      · refine wok.trans ?_
        by_cases z : i = 0
        · subst z; rfl
        · rw [show Table.pool (fun d => rests1 P t t1 l d (s.tasks d)) (some (i - 1)) = Table.pool s.tasks (some (i - 1)) from (la _).pool fun u hu => by cases hu; exact gg.its hi z]
      · show (rests1 P t t1 l (i - 1) (s.tasks (i - 1))).any _ = false
        rw [← k]; exact ok.plain z
    · rw [((hid loc gg).sees gg).withTask]; exact gg.made
  · -- official Lean's step
    rw [raw_at1 _ fun j y n hj => g'.sameThread (la _) (fun u y hy hv => by
      obtain ⟨z, hz, _, _, k3, _⟩ := same u y
      show (rests1 P t t1 l u (s.locked.tasks u)).bind _ = _
      rw [hy, hz]; exact k3) hj]
    have at_ := frame_raw (P := P) hi2 hw hf (F := .looked t t1 l) rfl
    have l0 : (s.locked.raw P).lock = none := rfl
    have tq : (s.locked.raw P).tasks = s.locked.tasks := rfl
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, tq, hx2, alive]
    simp only [State.goes, State.setTask, at_, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
    have th : ∀ S : LSt M L V, S.thread P { frames := .adds t t1 :: fs, worker := h0.worker } = some { frames := .adds t t1 :: fs.filterMap LFr.abs, worker := h0.worker } := fun S => by simp [LSt.thread, LFr.abs]
    simp only [th]
    have tab : ∀ y : Task L V, y = { x with code := restCode P t1 l } → upd s.locked.tasks t (some y) = fun d => rests1 P t t1 l d (s.locked.tasks d) := fun y e => by
      subst e; funext d; simp only [upd, rests1]; split
      · next e => subst e; rw [hx2]; rfl
      · rfl
    let F : Table L V → Option (State M L V) := fun T => some { s.locked.raw P with tasks := T, threads := upd (s.locked.raw P).threads i (some { frames := .adds t t1 :: fs.filterMap LFr.abs, worker := h0.worker }) }
    exact congrArg F (tab _ (by rw [← alive]; rfl))

end Tasks.LSt

#print axioms Tasks.LSt.looked_alive
