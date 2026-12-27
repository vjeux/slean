import TasksAsLeans.AddsLate

/-!
# The last reference to a task goes

`dies t x`: `t`, which was `x`, is dead, and so are those that waited for it, whose closures hold it.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc loc' : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}
  {t : Tid} {x : Task L V} {k : L}

def dies (t : Tid) (x : Task L V) : Tid → Option (Task L V) → Option (Task L V) := fun d y =>
  (if d = t then some { x with dead := true, canceled := true, code := none, deps := [] } else y).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y

/-- What it does to a task: nothing but that it may be dead, without code and without a list. -/
theorem dies_is (hx : S.tasks t = some x) (d : Tid) {y : Task L V} (hy : S.tasks d = some y) : ∃ z, dies t x d (some y) = some z ∧ z.kind = y.kind ∧ z.val = y.val ∧ z.promise = y.promise ∧
    ((d ≠ t ∧ x.deps.contains d = false ∧ z = y) ∨ (z.dead = true ∧ z.code = none ∧ (d = t → z.deps = []) ∧ (d ≠ t → z.deps = y.deps))) := by
  unfold dies
  by_cases e : d = t
  · subst e; rw [hx] at hy; cases hy
    simp only [↓reduceIte, Option.map_some]
    split <;> exact ⟨_, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl, fun _ => rfl, fun n => absurd rfl n⟩⟩
  · cases h : x.deps.contains d with
    | true => exact ⟨{ y with dead := true, code := none }, by simp only [e, ↓reduceIte, Option.map_some], rfl, rfl, rfl, .inr ⟨rfl, rfl, fun h => absurd h e, fun _ => rfl⟩⟩
    | false => exact ⟨y, by simp only [e, ↓reduceIte, Option.map_some, Bool.false_eq_true], rfl, rfl, rfl, .inl ⟨e, rfl, rfl⟩⟩

theorem dies_none (hx : S.tasks t = some x) {d : Tid} (hy : S.tasks d = none) : dies t x d none = none := by
  unfold dies
  have e : d ≠ t := fun e => by rw [e, hx] at hy; cases hy
  simp [e]

theorem dies_later (hx : S.tasks t = some x) : TLater S.tasks (fun d => dies t x d (S.tasks d)) none := fun u y hy => by
  obtain ⟨z, hz, k1, k2, _, k4⟩ := dies_is hx u hy
  refine ⟨z, by dsimp only; rw [hy]; exact hz, k1, fun e => by rw [k2]; exact e, fun _ => ⟨k1, fun e => by rw [k2]; exact e, ?_⟩⟩
  rcases k4 with ⟨_, _, rfl⟩ | ⟨a, b, _⟩
  · exact .inr ⟨rfl, id⟩
  · exact .inl ⟨a, b⟩

/-- slean's next state. -/
theorem dies_goes (h : S.At i c l fs w) (_hx : S.tasks t = some x) :
    (({ S.setTask t { x with dead := true, canceled := true, code := none, deps := [] } with
        tasks := fun d => ((S.setTask t { x with dead := true, canceled := true, code := none, deps := [] }).tasks d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y } : LSt M L V).goes i (.runs c k :: fs)) =
      S.then_ (dies t x) i (some { frames := .runs c k :: fs, worker := w }) 0 0 := by
  unfold then_; rw [← goes_at1 h]
  simp only [setTask, List.append_nil, Nat.add_zero, upd, dies]

/-- A whole list goes nowhere. -/
theorem placed_empty {a a' : Place → List Tid} (m : ∀ pl t, t ∈ a pl ↔ loc t = some pl) (n : ∀ pl, (a pl).Nodup) {A : Place} (e : a' A = []) (others : ∀ pl, pl ≠ A → a' pl = a pl) :
    (∀ pl u, u ∈ a' pl ↔ (if (a A).contains u then none else loc u) = some pl) ∧ ∀ pl, (a' pl).Nodup := by
  constructor
  · intro pl u
    by_cases hu : u ∈ a A
    · have c : (a A).contains u = true := by simpa using hu
      simp only [c, ↓reduceIte, reduceCtorEq, iff_false]
      by_cases h : pl = A
      · subst h; rw [e]; exact List.not_mem_nil
      · rw [others pl h]
        intro q
        have q1 := (m pl u).mp q; rw [(m A u).mp hu] at q1; exact h (Option.some.inj q1).symm
    · have c : (a A).contains u = false := by simpa using hu
      simp only [c, Bool.false_eq_true, ↓reduceIte]
      by_cases h : pl = A
      · subst h; rw [e, ← m]; exact ⟨fun q => absurd q List.not_mem_nil, fun q => absurd q hu⟩
      · rw [others pl h]; exact m pl u
  · intro pl
    by_cases h : pl = A
    · subst h; rw [e]; exact List.nodup_nil
    · rw [others pl h]; exact n pl

/-- **The invariant after a task's death.** Those that waited for it are nowhere; it itself, if it was in a list or in the queue, stays there. -/
theorem GoodAt.died (g : S.GoodAt P [] loc) (h : S.At i c l fs w) (hx : S.tasks t = some x) (hv : x.val = none) :
    (S.then_ (dies t x) i (some { frames := .runs c k :: fs, worker := w }) 0 0).GoodAt P [] (fun u => if (S.at_ [] (.dep t)).contains u then none else loc u) := by
  have dd : S.at_ [] (.dep t) = x.deps := by simp [at_, depsOf, hx]
  have ld : ∀ u ∈ x.deps, loc u = some (.dep t) := fun u hu => (g.mem (.dep t) u).mp (by rw [dd]; exact hu)
  have la := dies_later hx
  have at' : ∀ pl, pl ≠ .dep t → (S.then_ (dies t x) i (some { frames := .runs c k :: fs, worker := w }) 0 0).at_ [] pl = S.at_ [] pl := fun pl n => by
    rw [then_at]
    cases pl with
    | dep u =>
      have nu : u ≠ t := fun e => n (e ▸ rfl)
      show (dies t x u (S.tasks u)).elim [] _ = S.depsOf u
      unfold depsOf
      cases hu : S.tasks u with
      | none => rw [dies_none hx hu]
      | some y =>
        obtain ⟨z, hz, _, _, _, q⟩ := dies_is hx u hu
        rw [hz]
        rcases q with ⟨_, _, rfl⟩ | ⟨_, _, _, q⟩
        · rfl
        · exact q nu
    | left j => dsimp only; split
                · next e => subst e; simp only [at_, show S.threads j = _ from h]; rfl
                · rfl
    | runs j => dsimp only; split
                · next e => subst e; simp only [at_, show S.threads j = _ from h]; cases c <;> rfl
                · rfl
    | _ => rfl
  have atd : (S.then_ (dies t x) i (some { frames := .runs c k :: fs, worker := w }) 0 0).at_ [] (.dep t) = [] := by
    rw [then_at]
    show (dies t x t (S.tasks t)).elim [] _ = []
    obtain ⟨z, hz, _, _, _, q⟩ := dies_is hx t hx
    rw [hx, hz]
    rcases q with ⟨n, _⟩ | ⟨_, _, q, _⟩
    · exact absurd rfl n
    · exact q rfl
  have pm := placed_empty (loc := loc) g.mem g.nodup atd at'
  -- who still has a place had it before
  have was : ∀ u pl, (if (S.at_ [] (.dep t)).contains u then none else loc u) = some pl → loc u = some pl := fun u pl q => by
    split at q
    · cases q
    · exact q
  have cd : ∀ u, (S.at_ [] (.dep t)).contains u = x.deps.contains u := fun u => by rw [dd]
  refine g.then_ h (fun d => d = t ∨ x.deps.contains d = true) none pm la (fun _ e => by cases e) (fun d n => ?_) (fun d e => ?_) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ?_)
    (then_made g h (Nat.le_refl _))
  · -- all others are as they were
    have n1 : d ≠ t := fun e => n (.inl e)
    have n2 : x.deps.contains d = false := by cases q : x.deps.contains d with | false => rfl | true => exact absurd (.inr q) n
    refine ⟨by rw [cd, n2]; rfl, by unfold dies; simp [n1], fun y hy => ?_⟩
    obtain ⟨z, hz, _, _, _, q⟩ := dies_is hx d hy
    rcases q with ⟨_, _, rfl⟩ | ⟨a, b, _⟩
    · exact ⟨z, hz, rfl, rfl, fun _ => id, fun _ => .inr rfl⟩
    · -- (it isn't one that dies)
      have : dies t x d (some y) = some y := by unfold dies; simp only [n1, ↓reduceIte, Option.map_some, n2, Bool.false_eq_true]
      rw [this] at hz; cases hz
      exact ⟨y, this, rfl, rfl, fun _ => id, fun _ => .inr rfl⟩
  · -- those that die
    have there : ∃ y, S.tasks d = some y ∧ y.val = none := by
      rcases e with e | e
      · subst e; exact ⟨x, hx, hv⟩
      · obtain ⟨y, hy, q, _⟩ := g.task d _ (ld d (by simpa using e)); exact ⟨y, hy, q⟩
    obtain ⟨y, hy, yv⟩ := there
    obtain ⟨z, hz, k1, k2, k3, q⟩ := dies_is hx d hy
    have dead : z.dead = true ∧ z.code = none := by
      rcases q with ⟨n1, n2, _⟩ | ⟨a, b, _⟩
      · rcases e with e | e
        · exact absurd e n1
        · rw [n2] at e; cases e
      · exact ⟨a, b⟩
    have a1 : z.val.isSome = true → z.deps = [] ∧ z.code = none := fun e => by rw [k2, yv] at e; cases e
    refine ⟨(g.there d).mp (by simp [hy]), z, by rw [hy]; exact hz, ⟨a1, fun _ => dead.2, fun _ => dead.2, fun _ => dead.2, fun pl hp => ?_, fun pl hp n => ?_⟩⟩
    · have lp := was d pl hp
      obtain ⟨y', hy', _, p', ip⟩ := g.task d pl lp
      rw [hy] at hy'; cases hy'
      refine ⟨k2.trans yv, k3.trans p', ?_⟩
      cases pl with
      | queue p => exact ⟨k1.trans ip.1, .inl dead.1⟩
      | line => exact ⟨.inl dead.1, .inl dead.1⟩
      | dep u => exact .inl dead.1
      | left _ | limbo => exact .inl dead.1
      | runs _ => trivial
    · have o := g.own d pl (was d pl hp) n
      rw [then_other fun e => by rw [e, show S.threads i = _ from h] at o; cases o]; exact o
  · cases hy; exact g.goesOn h la (fun _ _ => by simp) _

/-- Official Lean's step, in the state `S`. -/
theorem drop_moves (g : S.GoodAt P [] loc) (h : S.At i c l fs w) (hx : S.tasks t = some x) (hv : x.val = none) (hd : x.dead = false) (a : P.act l = .drop t k) :
    Official.moves P (S.raw P) (.thread i) = some ((S.then_ (dies t x) i (some { frames := .runs c k :: fs, worker := w }) 0 0).raw P) := by
  rw [raw_at1 _ fun j y n hj => g.sameThread (dies_later hx) (fun u y hy _ => by
    obtain ⟨z, hz, _, k2, _⟩ := dies_is hx u hy
    show (dies t x u (S.tasks u)).bind _ = _
    rw [hy, hz]; exact k2) hj]
  have tx : (S.raw P).tasks t = some x := hx
  have l0 : (S.raw P).lock = none := rfl
  have tq : (S.raw P).tasks = S.tasks := rfl
  have tab : ∀ y : Task L V, y = { x with dead := true, canceled := true, code := none, deps := [] } →
      (fun d => (upd S.tasks t (some y) d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y) = fun d => dies t x d (S.tasks d) := fun y e => by
    subst e; rfl
  have th : ∀ S : LSt M L V, S.thread P { frames := .runs c k :: fs, worker := w } = some { frames := .runs c k :: fs.filterMap LFr.abs, worker := w } := fun S => by simp [LSt.thread, LFr.abs]
  simp only [Official.moves, Official.step, raw_at h, Option.bind_eq_bind, Option.bind_some, a, tx, hv, hd, l0, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  simp only [State.goes, State.setTask, raw_at h, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some, tq]
  rw [th]
  let F : Table L V → Option (State M L V) := fun T => some { S.raw P with tasks := T, threads := upd (S.raw P).threads i (some { frames := .runs c k :: fs.filterMap LFr.abs, worker := w }) }
  exact congrArg F (tab _ (by rw [← hv]))

theorem dies_hides (h : s.At i c l fs w) (hx : s.tasks t = some x) (nt : ¬ s.Has t) (nd : ∀ d ∈ x.deps, ¬ s.Has d) :
    s.Hides (dies t x) i (some { frames := .runs c k :: fs, worker := w }) [] 0 0 := by
  have keeps : ∀ d, s.Has d → ∀ o, dies t x d o = o := fun d a o => by
    have n1 : d ≠ t := fun e => nt (e ▸ a)
    have n2 : x.deps.contains d = false := by cases q : x.deps.contains d with | false => rfl | true => exact absurd a (nd d (by simpa using q))
    unfold dies; rw [n2]; simp only [n1, ↓reduceIte, Bool.false_eq_true]; cases o <;> rfl
  refine ⟨goes_thread h, fun d a => keeps d a none, fun d a y => ⟨y, keeps d a _, rfl, rfl, rfl, keeps d a _⟩, fun d y => ?_, fun d y hy _ => ?_, rfl⟩
  · unfold dies
    by_cases e : d = t
    · simp only [e, ↓reduceIte]
    · simp only [e, ↓reduceIte, Option.map_some]; split <;> rfl
  · obtain ⟨z, hz, _, k2, _⟩ := dies_is hx d hy
    rw [hz]; exact k2

/-- **One that's dead already.** (No program does that: a reference that's gone can't go again.) -/
theorem drop_dead (g : s.Inv P) (h : s.At i c l fs w) (a : P.act l = .drop t k) (hx : s.tasks t = some x) (hd : x.dead = true) : ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  have hi : s.threads i = some { frames := .runs c l :: fs, worker := w } := h
  refine ⟨s.goes i (.runs c k :: fs), ?_, g.one (by rw [show s.threads i = _ from h]; rfl) ?_ (g.goes' _ h) (g.passes' h _)⟩
  · unfold Line.step
    simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, hx, hd, Bool.or_true]
    rfl
  · obtain ⟨loc, gg⟩ := g.good
    have fr := gg.fresh h
    rw [goes_abs' P fr h]
    have dead : ((s.abs P).tasks t).any (·.dead) = true := by
      have q := locked_keeps s t
      rw [hx] at q
      show (s.locked.tasks t).any _ = true
      cases h : s.locked.tasks t with
      | none => rw [h] at q; cases q
      | some z => rw [h] at q; simp only [Option.map_some, Option.some.injEq] at q; exact (show z.dead = x.dead from congrArg Task.dead (a₁ := bare z) (a₂ := bare x) q).trans hd
    simp only [Official.moves, Official.step, abs_at P fr h, Option.bind_eq_bind, Option.bind_some, a]
    cases h1 : (s.abs P).tasks t with
    | none => rw [h1] at dead; cases dead
    | some y => have : y.dead = true := by simpa [h1] using dead
                simp [this, show (s.abs P).lock = none from rfl]

/-- **One that has begun, or a promise:** it isn't in the line, nor in the queue, so its death needs no lock. -/
theorem drop_begun (g : s.Inv P) (h : s.At i c l fs w) (a : P.act l = .drop t k) (hx : s.tasks t = some x) (hv : x.val = none) (hd : x.dead = false) (hc : x.code = none) :
    ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have hi : s.threads i = some { frames := .runs c l :: fs, worker := w } := h
  have hx2 := locked_begun s hx hc
  have hl : s.locked.At i c l fs w := locked_thread gg h
  -- it's in no place that the line changes
  have nt : ∀ loc, s.GoodAt P [] loc → ¬ s.Has t := fun loc gg q => by
    have code : ∀ pl, loc t = some pl → (∃ p, pl = .queue p) ∨ pl = .line → False := fun pl e q => by
      obtain ⟨y, hy, _, _, ip⟩ := gg.task t pl e
      rw [hx] at hy; cases hy
      have cb : CanBegin s.tasks x := by rcases q with ⟨p, rfl⟩ | rfl <;> exact ip.2
      have := CanBegin.code cb hd; rw [hc] at this; cases this
    rcases gg.has_loc q with ⟨p, e⟩ | e
    · exact code _ e (.inl ⟨p, rfl⟩)
    · exact code _ e (.inr rfl)
  have nd : ∀ loc, s.GoodAt P [] loc → ∀ d ∈ x.deps, ¬ s.Has d := fun loc gg d hd' q => by
    have ld : loc d = some (.dep t) := (gg.mem (.dep t) d).mp (by simp [at_, depsOf, hx, hd'])
    rcases gg.has_loc q with ⟨p, e⟩ | e <;> rw [ld] at e <;> cases e
  refine ⟨s.then_ (dies t x) i (some { frames := .runs c k :: fs, worker := w }) 0 0, ?_, ?_⟩
  · unfold Line.step
    have e1 : (x.val.isSome || x.dead) = false := by rw [hv, hd]; rfl
    have e2 : x.code.isNone = true := by rw [hc]; rfl
    simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, hx, e1, e2]
    exact congrArg some (dies_goes h hx)
  · exact Hides.done g (fun loc gg => dies_hides h hx (nt loc gg) (nd loc gg)) (fun loc gg => ⟨_, gg.died h hx hv⟩) (fun loc g' _ => drop_moves g' hl hx2 hv hd a)

/-- **One that hasn't begun, with the lock,** and so with the line worked off. By then it may have begun. -/
theorem drop_locked (g : s.Inv P) (h : s.At i c l fs w) (a : P.act l = .drop t k) (hx : s.tasks t = some x) (hv : x.val = none) (hd : x.dead = false) (hc : x.code.isSome = true) :
    ∃ s1, Line.step P s i = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have hi : s.threads i = some { frames := .runs c l :: fs, worker := w } := h
  have hl : s.locked.At i c l fs w := locked_thread gg h
  obtain ⟨loc2, g2⟩ := gg.go s.line rfl
  have g2 : s.locked.GoodAt P [] loc2 := g2
  obtain ⟨x2, hx2, hv2, hd2⟩ : ∃ x2, s.locked.tasks t = some x2 ∧ x2.val = none ∧ x2.dead = false := by
    have q := locked_keeps s t
    rw [hx] at q
    cases h : s.locked.tasks t with
    | none => rw [h] at q; cases q
    | some z =>
      rw [h] at q; simp only [Option.map_some, Option.some.injEq] at q
      exact ⟨z, rfl, (congrArg Task.val q).trans hv, (congrArg Task.dead q).trans hd⟩
  have ln : (s.locked.then_ (dies t x2) i (some { frames := .runs c k :: fs, worker := w }) 0 0).line = [] := then_line.trans (locked_line s)
  have st : (s.locked.then_ (dies t x2) i (some { frames := .runs c k :: fs, worker := w }) 0 0).Settled := by
    -- no count changes
    have cn := fun p => tr_counts (φ := dies t x2) (h := some ({ frames := .runs c k :: fs, worker := w } : LTh L)) (ext := []) (δ := 0) (β := 0) (m := id) g2 hl p
    have h' : s.locked.threads i = some { frames := .runs c l :: fs, worker := w } := hl
    refine (g.locked).tr ?_ ?_
    · have := cn (·.worker); rw [h'] at this; simp only [Option.any_some] at this
      unfold withTask coming
      show _ + (s.locked.back + 0) + ((s.locked.line ++ []).filter _).length = _
      rw [List.append_nil]; omega
    · have := cn (fun h => h.worker && !h.lends); rw [h'] at this; simp only [Option.any_some] at this
      unfold busy coming
      rw [leaving_tr]
      show _ + (s.locked.back + 0) + ((s.locked.line ++ []).filter _).length + (s.locked.leaving + 0) = _
      rw [List.append_nil, List.map_nil, List.sum_nil]; omega
  refine ⟨(s.locked.then_ (dies t x2) i (some { frames := .runs c k :: fs, worker := w }) 0 0).gives, ?_, g.lockedDone (by rw [show s.threads i = _ from h]; rfl) (drop_moves g2 hl hx2 hv2 hd2 a) (g2.died hl hx2 hv2) ln st fun j n e => by rw [then_other n]; exact e⟩
  unfold Line.step
  have e1 : (x.val.isSome || x.dead) = false := by rw [hv, hd]; rfl
  have e2 : x.code.isNone = false := by cases h : x.code <;> simp_all
  simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a, hx, e1, e2, hx2]
  exact congrArg (fun S : LSt M L V => some S.gives) (dies_goes hl hx2)

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.died
#print axioms Tasks.LSt.drop_moves
#print axioms Tasks.LSt.drop_begun
#print axioms Tasks.LSt.drop_dead
#print axioms Tasks.LSt.drop_locked
