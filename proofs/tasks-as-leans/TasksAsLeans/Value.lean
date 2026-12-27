import TasksAsLeans.Stage

/-!
# A value is stored

`GoodAt.valued`: for any live task that has begun and has no value, a promise's among them. Those that waited for it are in the limbo; the thread `i` goes on with `fs0`.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place} {i : Thr} {h0 : LTh L}

/-- Where the tasks are then: `t` is nowhere, unless it's a promise's, which was nowhere already. -/
def valLoc (loc : Tid → Option Place) (t : Tid) (l : List Tid) (u : Tid) : Option Place := if l.contains u then some .limbo else if u = t then none else loc u

/-- **A value is stored.** `ours`: `t` runs on the thread `i`, on top of the rest `fs0`; or it's a promise's and `fs0` is all that the thread is at. -/
theorem GoodAt.valued (g : s.GoodAt P [] loc) {t : Tid} {x : Task L V} (hi : s.threads i = some h0) (hx : s.tasks t = some x) (_hv : x.val = none) (hc : x.code = none)
    (v : V) {fs0 : List (LFr L)} (lo : leftOver h0.frames = leftOver fs0) (ours : (loc t = some (.runs i) ∧ running h0.frames = t :: running fs0) ∨ (loc t = none ∧ running h0.frames = running fs0))
    (st : Stack s.tasks i fs0) (cal : ∀ f ∈ fs0, f.calm = true) (bg : ∀ u ∈ running fs0, ∃ x, s.tasks u = some x ∧ x.code = none) :
    (s.then_ (endTasks t x v) i (restOf fs0 h0.worker) 0 0).GoodAt P x.deps (valLoc loc t x.deps) := by
  have la := endTasks_later hx hc v
  have ok := g.thread i h0 hi
  have il : i ≤ s.nextTask := Nat.le_of_not_lt fun q => by have := g.threads i q; rw [hi] at this; cases this
  have ld : ∀ u ∈ x.deps, loc u = some (.dep t) := fun u hu => (g.mem (.dep t) u).mp (by simp [at_, depsOf, hx, hu])
  have dq : ∀ u, u ≠ t → ((endTasks t x v u (s.tasks u)).elim [] fun y => y.deps) = s.depsOf u := fun u ne => by
    simp only [endTasks, ne, ↓reduceIte, depsOf]
    split
    · cases s.tasks u <;> rfl
    · rfl
  have dt : ((endTasks t x v t (s.tasks t)).elim [] fun y => y.deps) = [] := by simp only [endTasks, ↓reduceIte]; split <;> rfl
  -- `t` is over with the thread, then those that waited go into the limbo
  have p1 := placed_over g.mem g.nodup (A := .runs i) (gone := if loc t = none then none else some t) (q := running fs0) (by
    rcases ours with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [at_, hi, h1, h2]
    · simp [at_, hi, h1, h2])
  have p2 := placed_list (a' := (s.then_ (endTasks t x v) i (restOf fs0 h0.worker) 0 0).at_ x.deps) p1.1 p1.2 (A := .dep t) (B := .limbo) (by simp) (l := x.deps) (q1 := []) (q2 := [])
    (by simp [at_, depsOf, hx]) (by rw [then_at]; exact dt) (by simp [at_]) (by rw [then_at]; simp) fun pl n1 n2 => by
      rw [then_at]
      cases pl with
      | limbo => exact absurd rfl n2
      | dep u =>
        have nu : u ≠ t := fun e => n1 (e ▸ rfl)
        simp only [reduceCtorEq, ↓reduceIte]; exact dq u nu
      | left j =>
        simp only [reduceCtorEq, ↓reduceIte]; split
        · next e => subst e; simp only [at_, hi, Option.elim_some]; rw [lo]; exact restOf_elim fs0 _ leftOver rfl
        · rfl
      | runs j =>
        by_cases nj : j = i
        · subst nj; simp only [↓reduceIte]; exact restOf_elim fs0 _ running rfl
        · simp [nj]
      | _ => rfl
  have same : ∀ u y, u ≠ t → ∃ z, endTasks t x v u (some y) = some z ∧ z.val = y.val ∧ z.promise = y.promise ∧ z.deps = y.deps ∧ z.code = y.code ∧ z.dead = y.dead := fun u y n => by
    simp only [endTasks, n, ↓reduceIte]; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have att : ∃ z, endTasks t x v t (s.tasks t) = some z ∧ z.val = some v ∧ z.deps = [] ∧ z.code = none ∧ z.promise = x.promise := by
    simp only [endTasks, ↓reduceIte]; split <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have nd : t ∉ x.deps := fun h => by
    have q := ld t h
    rcases ours with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at q <;> cases q
  have nc : x.deps.contains t = false := by simpa using nd
  have eqLoc : ∀ u, (if x.deps.contains u then some Place.limbo else if (if loc t = none then none else some t) = some u then none else loc u) = valLoc loc t x.deps u := fun u => by
    unfold valLoc
    cases hcu : x.deps.contains u with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases e : u = t
      · subst e
        by_cases n : loc u = none
        · simp [n]
        · simp [n]
      · have e' : ¬ t = u := fun q => e q.symm
        by_cases n : loc t = none <;> simp [n, e, e']
  have ow : ∀ u pl, loc u = some pl → pl ≠ .runs (u + 1) → (s.then_ (endTasks t x v) i (restOf fs0 h0.worker) 0 0).threads (u + 1) = none := fun u pl h1 h2 => by
    have n := g.own u pl h1 h2
    rw [then_other fun e => by rw [e, hi] at n; cases n]; exact n
  refine g.then_ hi (fun u => u = t ∨ u ∈ x.deps) none ⟨fun pl u => by rw [p2.1 pl u, eqLoc], p2.2⟩ la (fun _ e => by cases e) (fun u n => ⟨?_, ?_, fun y hy => ?_⟩) (fun u c => ?_)
    (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ?_) (then_made g hi (by unfold restOf; split <;> simp))
  · have n1 : u ≠ t := fun h => n (.inl h)
    have n2 : x.deps.contains u = false := by simpa using fun h => n (.inr h)
    unfold valLoc; rw [n2]; simp only [Bool.false_eq_true, ↓reduceIte, n1]
  · have n1 : u ≠ t := fun h => n (.inl h)
    simp only [endTasks, n1, ↓reduceIte]; split <;> rfl
  · have n1 : u ≠ t := fun h => n (.inl h)
    obtain ⟨z, hz, a1, a2, a3, a4, a5⟩ := same u y n1
    exact ⟨z, hz, a1, a2, fun _ e => a3.trans e, fun _ => .inr a5⟩
  · by_cases e : u = t
    · subst e
      obtain ⟨z, hz, a1, a2, a3, a4⟩ := att
      refine ⟨(g.there u).mp (by simp [hx]), z, hz, fun _ => ⟨a2, a3⟩, fun _ => a3, fun _ => a3, fun _ => a3, fun pl e => ?_, fun pl e _ => ?_⟩
      · unfold valLoc at e; rw [nc] at e; simp at e
      · unfold valLoc at e; rw [nc] at e; simp at e
    · have hu : u ∈ x.deps := c.resolve_left e
      obtain ⟨y, hy, b1, b2, b3⟩ := g.task u _ (ld u hu)
      obtain ⟨z, hz, a1, a2, a3, a4, a5⟩ := same u y e
      have hcu : x.deps.contains u = true := by simpa using hu
      refine ⟨(g.there u).mp (by simp [hy]), z, by rw [hy]; exact hz, fun q => ?_, fun q => a4.trans (g.promise u y hy (a2 ▸ q)), fun q => a4.trans (g.dead u y hy (a5 ▸ q)), fun q => ?_, fun pl q => ?_,
        fun pl q _ => ow u _ (ld u hu) (by simp)⟩
      · rw [a1, b1] at q; cases q
      · unfold valLoc at q; rw [hcu] at q; cases q
      · unfold valLoc at q; rw [hcu] at q; cases q
        refine ⟨a1.trans b1, a2.trans b2, ?_⟩
        rcases b3 with d | ⟨c', hc'⟩
        · exact .inl (a5.trans d)
        · refine .inr ⟨some t, c', a4.trans hc', fun w hw => ?_⟩
          cases hw
          obtain ⟨z', hz', q1, _⟩ := att
          show (endTasks t x v t (s.tasks t)).any _ = true
          rw [hz']; simp [q1]
  · obtain ⟨ne, rfl⟩ := restOf_some hy
    refine ⟨ne, la.stack st, fun f hf => cal f (List.mem_of_mem_tail hf), (calm_running cal).mpr fun u hu => la.noCode (by simp) (bg u hu), ?_, ⟨rfl, rfl, rfl⟩, fun z => ?_⟩
    · refine ok.worker.trans ?_
      by_cases z : i = 0
      · subst z; rfl
      · rw [show Table.pool (fun d => endTasks t x v d (s.tasks d)) (some (i - 1)) = Table.pool s.tasks (some (i - 1)) from la.pool fun u hu => by cases hu; exact g.its hi z]
    · have q := ok.plain z
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (g.its hi z)
      obtain ⟨y', hy', ky, _⟩ := la _ y hy
      show (endTasks t x v (i - 1) (s.tasks (i - 1))).any _ = false
      have hy2 : endTasks t x v (i - 1) (s.tasks (i - 1)) = some y' := hy'
      rw [hy2]; rw [hy] at q; simp only [Option.any_some, ky] at q ⊢; exact q

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.valued
