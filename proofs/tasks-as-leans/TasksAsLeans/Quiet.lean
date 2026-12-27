import TasksAsLeans.Promise

/-!
# A step that hands nothing in, in general

`then_`: some tasks change and the thread `i` is another one. `GoodAt.then_` says what's asked for the invariant, `Hides.done` what's asked for the whole step:
that official Lean's thread `i` does the same in the state with the line worked off.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc loc' : Tid → Option Place} {lim : List Tid}
  {φ : Tid → Option (Task L V) → Option (Task L V)} {i : Thr} {h : Option (LTh L)} {δ β : Nat}

/-- The state after a step of the thread `i` that hands nothing in. -/
abbrev then_ (s : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) (i : Thr) (h : Option (LTh L)) (δ β : Nat) : LSt M L V := s.tr φ (at1 i h) id [] δ β

theorem then_other {j : Thr} (n : j ≠ i) : (s.then_ φ i h δ β).threads j = s.threads j := by show at1 i h j _ = _; simp [at1, n]
theorem then_own : (s.then_ φ i h δ β).threads i = h := by show at1 i h i _ = _; simp [at1]
theorem then_line : (s.then_ φ i h δ β).line = s.line := List.append_nil _

/-- Where the tasks are after it. -/
theorem then_at (pl : Place) : (s.then_ φ i h δ β).at_ lim pl = match pl with
    | .dep t => (φ t (s.tasks t)).elim [] (·.deps)
    | .left j => if j = i then h.elim [] fun y => leftOver y.frames else s.at_ [] (.left j)
    | .runs j => if j = i then h.elim [] fun y => running y.frames else s.at_ [] (.runs j)
    | .limbo => lim
    | pl => s.at_ [] pl := by
  cases pl with
  | line => simp only [at_, then_line]
  | left j =>
    simp only [at_]
    split
    · next e => subst e; rw [then_own]
    · next e => rw [then_other e]
  | runs j =>
    simp only [at_]
    split
    · next e => subst e; rw [then_own]
    · next e => rw [then_other e]
  | _ => rfl

/-- **The invariant after such a step:** `C` are the tasks that change, `t0` is the one that begins or gets the rest of its code, on the thread `i`. -/
theorem GoodAt.then_ {lim0 : List Tid} (g : s.GoodAt P lim0 loc) {h0 : LTh L} (hi : s.threads i = some h0) (C : Tid → Prop) (t0 : Option Tid)
    (places : (∀ pl t, t ∈ (s.then_ φ i h δ β).at_ lim pl ↔ loc' t = some pl) ∧ ∀ pl, ((s.then_ φ i h δ β).at_ lim pl).Nodup)
    (later : TLater s.tasks (fun d => φ d (s.tasks d)) t0) (by_ : ∀ t, some t = t0 → C t ∧ ∀ j, loc t = some (.runs j) → j = i)
    (same : ∀ t, ¬ C t → loc' t = loc t ∧ φ t none = none ∧ ∀ x, s.tasks t = some x → ∃ y, φ t (some x) = some y ∧ y.val = x.val ∧ y.promise = x.promise ∧
      (x.val.isSome = true → x.deps = [] → y.deps = []) ∧ (y.dead = true → y.code = none ∨ y.dead = x.dead))
    (mine : ∀ t, C t → t < s.nextTask + δ ∧ ∃ y, φ t (s.tasks t) = some y ∧ (s.then_ φ i h δ β).TaskOk loc' t y)
    (more : ∀ t, s.nextTask ≤ t → t < s.nextTask + δ → C t)
    (thr : ∀ y, h = some y → ThreadOk P (fun d => φ d (s.tasks d)) i y)
    (made : (s.then_ φ i h δ β).withTask ≤ s.made) : (s.then_ φ i h δ β).GoodAt P lim loc' := by
  have il : i ≤ s.nextTask := Nat.le_of_not_lt fun q => by have := g.threads i q; rw [hi] at this; cases this
  refine g.next C t0 places later (fun t e => (by_ t e).1) (Nat.le_add_right _ _) (fun t n => ?_) mine more (fun j => ?_) made
  · obtain ⟨a, b, c⟩ := same t n
    refine ⟨a, fun e => by show φ t (s.tasks t) = none; rw [e]; exact b, fun x hx => ?_⟩
    obtain ⟨y, hy, k⟩ := c x hx
    exact ⟨y, by show φ t (s.tasks t) = some y; rw [hx]; exact hy, k⟩
  · by_cases ej : j = i
    · subst ej
      refine .inr ⟨.inr (Nat.le_trans il (Nat.le_add_right _ _)), fun y hy => thr y (by rw [← hy, then_own]), fun t _ e pl hl n => ?_⟩
      have := g.own t pl hl (by rw [e]; exact n)
      rw [e, hi] at this; cases this
    · refine .inl ⟨then_other ej, fun y hy u hu e' => ?_⟩
      -- who runs `t0` is the thread `i`
      rw [then_other ej] at hy
      have l1 := g.runs_there hy hu
      exact ej ((by_ u e').2 j l1)

/-- **Such a step whole:** official Lean's thread `i` does the same in the state with the line worked off, `S`. -/
theorem Hides.done (g : s.Inv P) (d : ∀ loc, s.GoodAt P [] loc → s.Hides φ i h [] δ β) (good : ∀ loc, s.GoodAt P [] loc → (s.then_ φ i h δ β).Good P)
    (step : ∀ loc, s.locked.GoodAt P [] loc → s.locked.nextTask = s.nextTask →
      Official.moves P (s.locked.raw P) (.thread i) = some ((s.locked.then_ φ i h δ β).raw P)) : Done P i s (s.then_ φ i h δ β) := by
  have st := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := g
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  refine ⟨?_, ⟨good loc gg, fun hl => (d loc gg).settled gg (still (by simpa [then_line] using hl))⟩, fun j n => .inl ((d loc gg).past gg n)⟩
  rw [abs_raw, abs_raw, (d loc gg).locked gg]
  exact .one (step loc' g' (go_shut s.line s).2.2) (.inr (st.quiet g'.toShape (locked_line s))) (g'.calm i (by obtain ⟨y, hy, _⟩ := (d loc gg).thread; rw [locked_thread gg hy]; rfl))

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.then_
#print axioms Tasks.LSt.Hides.done
