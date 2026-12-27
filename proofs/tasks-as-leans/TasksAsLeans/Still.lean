import TasksAsLeans.HandIn
import TasksAsLeans.Statement

/-!
# Once the line is worked off nothing could start

`Settled` is what official Lean's side asks of the state after an end: that no worker who comes finds anything to do. It holds after each entry, since each ends with `starts`. So it
holds with the line worked off if it does where nothing is in the line. `Inv` is the invariant with that.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V}

theorem GoodAt.works1_settled (e : Entry) {loc : Tid → Option Place}
    (g : s.GoodAt P e.free loc) (ns : ∀ u ∈ e.free, s.isSync u = false) : (s.works1 e).Settled := by
  have g' : s.GoodAt P (e.free ++ []) loc := by rw [List.append_nil]; exact g
  have k : Keeps s (s.spare (s.none_ e.settle) e) := .of_tasks (spare_tasks _ _ _)
  obtain ⟨_, g2, _, _⟩ := (g'.spare (s.none_ e.settle) e).hands (s.none_ e.settle) e.free fun u hu => (k.isSync u).trans (ns u hu)
  rw [works1_any]
  exact starts_leaves _ (Nat.le_refl _) g2.toQueue

theorem GoodAt.go_settled : ∀ (es : List Entry) {s : LSt M L V} {loc : Tid → Option Place},
    s.GoodAt P [] loc → s.line = es → (es = [] → s.Settled) → (locked.go es s).Settled
  | [], _, _, _, _, h => h rfl
  | e :: es, s, _, g, h, _ => by
    obtain ⟨l1, g1⟩ := g.works1 h
    refine GoodAt.go_settled es g1 (works1_line ..) fun _ => ?_
    obtain ⟨_, gt, ns⟩ := g.takes h
    rw [List.append_nil] at gt
    exact GoodAt.works1_settled e gt ns

/-- **What holds in every state of slean's manager between two steps.** -/
structure Inv (P : Prog M L V) (s : LSt M L V) : Prop where
  good : s.Good P
  /-- Where nothing is in the line nothing could start. -/
  still : s.line = [] → s.Settled

theorem Inv.locked (i : s.Inv P) : s.locked.Settled := by
  obtain ⟨loc, g⟩ := i.good
  exact g.go_settled s.line rfl i.still

/-- At the start nobody waits, and nothing is queued. -/
theorem start_inv (n : Nat) (mem : M) (main : L) : (Line.start n mem main : LSt M L V).Inv P := by
  have two : ∀ (i : Thr) (h : LTh L), (Line.start n mem main : LSt M L V).threads i = some h → i = 0 ∧ h = { frames := [.runs none main] } := fun i h e => by
    simp only [Line.start] at e; split at e
    · next q => cases e; exact ⟨q, rfl⟩
    · cases e
  refine ⟨⟨fun _ => none, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => .inl ?_⟩
  · intro pl t
    simp only [reduceCtorEq, iff_false]
    cases pl with
    | left i | runs i =>
      simp only [at_, Line.start]
      split <;> simp [leftOver, running]
    | _ => simp [at_, Line.start, depsOf]
  · intro pl
    cases pl with
    | left i | runs i =>
      simp only [at_, Line.start]
      split <;> simp [leftOver, running]
    | _ => simp [at_, Line.start, depsOf]
  · intro t pl h; cases h
  · intro t pl h; cases h
  · intro t x h; cases h
  · intro t x h; cases h
  · intro t x h; cases h
  · intro t x h; cases h
  · intro t; simp [Line.start]
  · intro i hi
    have hi' : 0 < i := hi
    have : i ≠ 0 := fun e => by rw [e] at hi'; exact Nat.lt_irrefl _ hi'
    simp [Line.start, this]
  · intro i h e
    obtain ⟨rfl, rfl⟩ := two i h e
    exact ⟨by simp, ⟨rfl, rfl⟩, by simp, (by intro u hu; simp [running] at hu), rfl, ⟨rfl, rfl, rfl⟩, fun n => absurd rfl n⟩
  · simp [Line.start, withTask, count, coming]
  · simp [Line.start, idle]

end Tasks.LSt

#print axioms Tasks.LSt.Inv.locked
#print axioms Tasks.LSt.start_inv
