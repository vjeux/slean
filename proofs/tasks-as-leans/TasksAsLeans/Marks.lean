import TasksAsLeans.Link

/-!
# Who waits for good

Whoever waits without having given up a place looks in official Lean's state as if it hadn't asked yet (`Stays`): that's right as long as it's told some day. One that's never told
has to wait there, too, or it could go on for ever and never would. So in a run of slean's those are marked (`marks`), from the step on in which they begin to wait: then
that step is official Lean's step into the wait. slean's own steps don't read the mark (`moves_wear`).
-/

namespace Tasks
open LSt
variable {M L V : Type} {P : Prog M L V} {S : LSt M L V} (ours : Run (LSt M L V) Line.Who S (Line.moves P))

/-- From `k` on the thread `j` waits, has given up no place, and nobody tells it. -/
def ForGood (k : Nat) (j : Thr) : Prop := ∀ m, k ≤ m → ∃ h, (ours.at_ m).threads j = some h ∧ h.waits.isSome = true ∧ h.lends = false ∧ h.told = false

theorem ForGood.later {k k' : Nat} {j : Thr} (h : ForGood ours k j) (l : k ≤ k') : ForGood ours k' j := fun m q => h m (Nat.le_trans l q)

open Classical in
noncomputable def marks (k : Nat) : Thr → Bool := fun j => decide (ForGood ours k j)
theorem marks_is {k : Nat} {j : Thr} : marks ours k j = true ↔ ForGood ours k j := by unfold marks; simp
theorem marks_not {k : Nat} {j : Thr} : marks ours k j = false ↔ ¬ ForGood ours k j := by unfold marks; simp

theorem marks_eq {k k' : Nat} {j : Thr} (h : ForGood ours k j ↔ ForGood ours k' j) : marks ours k j = marks ours k' j := by
  cases q : marks ours k' j with
  | true => exact (marks_is ours).mpr (h.mpr ((marks_is ours).mp q))
  | false => exact (marks_not ours).mpr fun x => (marks_not ours).mp q (h.mp x)

/-- The run with its marks. -/
noncomputable def marked (k : Nat) : LSt M L V := (ours.at_ k).wear (marks ours k)

theorem marked_thread {k : Nat} {j : Thr} {h : LTh L} (e : (marked ours k).threads j = some h) : ∃ y, (ours.at_ k).threads j = some y ∧ h = { y with asked := marks ours k j } := by
  have e : ((ours.at_ k).threads j).map _ = some h := e
  cases hy : (ours.at_ k).threads j with
  | none => rw [hy] at e; cases e
  | some y => rw [hy] at e; cases e; exact ⟨y, rfl, rfl⟩

/-- What a step of the marked run is. -/
def Goes1 (P : Prog M L V) (s s1 : LSt M L V) : Option Line.Who → Prop
  | none => s1 = s
  | some w => Link P s s1 w

theorem mark_step {k : Nat} (g : (ours.at_ k).Inv P) (u : (ours.at_ k).Unmarked) (gw : (marked ours k).Inv P) :
    (ours.at_ (k + 1)).Inv P ∧ (ours.at_ (k + 1)).Unmarked ∧ (marked ours (k + 1)).Inv P ∧ Goes1 P (marked ours k) (marked ours (k + 1)) (ours.who k) := by
  have go := ours.goes k
  cases hw : ours.who k with
  | none =>
    rw [hw] at go
    have go : ours.at_ (k + 1) = ours.at_ k := go
    have m : marks ours (k + 1) = marks ours k := by
      funext j
      have : ForGood ours (k + 1) j ↔ ForGood ours k j := ⟨fun h m l => by
        by_cases e : m = k
        · rw [e, ← go]; exact h _ (Nat.le_refl _)
        · exact h m (Nat.lt_of_le_of_ne l (Ne.symm e)), fun h => h.later ours (Nat.le_succ _)⟩
      exact marks_eq ours this
    have t : marked ours (k + 1) = marked ours k := by unfold marked; rw [m, go]
    exact ⟨go ▸ g, go ▸ u, t ▸ gw, t⟩
  | some w =>
    rw [hw] at go
    have go : Line.moves P (ours.at_ k) w = some (ours.at_ (k + 1)) := go
    have u1 := moves_unmarked g u go
    have g1 := (moves_link g (fun i h _ hi => u i h hi) u1.untold go).1
    refine ⟨g1, u1, ?_⟩
    -- whoever moves doesn't wait for good
    have notW : ∀ i, w = .thread i → ¬ ForGood ours k i := fun i e fg => by
      obtain ⟨h, hi, h1, h2, h3⟩ := fg k (Nat.le_refl _)
      obtain ⟨ts, h1⟩ := Option.isSome_iff_exists.mp h1
      rw [e] at go
      have go : Line.step P (ours.at_ k) i = some _ := go
      unfold Line.step at go
      simp [hi, h1, h2, h3] at go
    -- nobody but the one that moves begins to wait in this step
    have notNew : ∀ j, w ≠ .thread j → ForGood ours (k + 1) j → ForGood ours k j := fun j n fg m l => by
      by_cases e : m = k
      · subst e
        obtain ⟨h1, hj1, w1, l1, t1⟩ := fg _ (Nat.le_refl _)
        have fr := moves_frame g n go
        cases hj : (ours.at_ m).threads j with
        | none => have := fr.new hj h1 hj1; rw [this] at w1; cases w1
        | some h =>
          obtain ⟨tb, lb, q, a, c⟩ := fr.thread h hj
          rw [hj1] at q; cases q
          simp only at w1 l1 t1
          refine ⟨h, rfl, w1, ?_, ?_⟩
          · rcases c with c | ⟨_, c⟩
            · rw [← c]; exact l1
            · rw [t1] at c; cases c
          · cases q : h.told with
            | false => rfl
            | true => rw [a q] at t1; cases t1
      · exact fg m (Nat.lt_of_le_of_ne l (Ne.symm e))
    have mw := moves_wear g (A := marks ours k) (fun t n => (marks_not ours).mpr fun fg => by obtain ⟨h, hh, _⟩ := fg k (Nat.le_refl _); rw [n] at hh; cases hh) (w := w)
      (fun i e => (marks_not ours).mpr (notW i e)) (fun i h _ hi => u i h hi)
    rw [go, Option.map_some] at mw
    by_cases new : ∃ j, ForGood ours (k + 1) j ∧ ¬ ForGood ours k j
    · -- one begins to wait for good
      obtain ⟨j, f1, f0⟩ := new
      have e : w = .thread j := Classical.byContradiction fun n => f0 (notNew j n f1)
      subst e
      obtain ⟨h1, hj1, w1, l1, t1⟩ := f1 _ (Nat.le_refl _)
      have go : Line.step P (ours.at_ k) j = some (ours.at_ (k + 1)) := go
      rcases step_own g go with q | ⟨c, l, fs, wk, a, ⟨h, q, q1⟩ | ⟨ts, act, no, q⟩⟩
      · rw [(q h1 hj1).1] at w1; cases w1
      · rw [hj1] at q; cases q; rw [l1] at q1; cases q1
      · have ha : (marked ours k).At j c l fs wk := by
          show wearTh _ j ((ours.at_ k).threads j) = _
          rw [show (ours.at_ k).threads j = _ from a]; simp only [wearTh, Option.map_some, (marks_not ours).mpr f0]
        have e1 : marked ours (k + 1) = (marked ours k).setThread j { frames := .runs c l :: fs, worker := wk, waits := some ts, asked := true } := by
          unfold marked; rw [q]
          simp only [LSt.wear, LSt.setThread]; congr 1; funext i
          simp only [upd]; split
          · next e => subst e; simp only [wearTh, Option.map_some, (marks_is ours).mpr f1]
          · next ne =>
            have : marks ours (k + 1) i = marks ours k i := by
              have : ForGood ours (k + 1) i ↔ ForGood ours k i := ⟨notNew i fun e => ne (by cases e; rfl), fun h => h.later ours (Nat.le_succ _)⟩
              exact marks_eq ours this
            unfold wearTh; rw [this]
        have d := asks_done gw ha (ts := ts) act no
        rw [e1]; exact ⟨d.2.1, .inl d.1⟩
    · have m : marks ours (k + 1) = marks ours k := by
        funext j
        have : ForGood ours (k + 1) j ↔ ForGood ours k j := ⟨fun h => Classical.byContradiction fun n => new ⟨j, h, n⟩, fun h => h.later ours (Nat.le_succ _)⟩
        exact marks_eq ours this
      have e1 : (ours.at_ (k + 1)).wear (marks ours k) = marked ours (k + 1) := by unfold marked; rw [m]
      rw [e1] at mw
      exact moves_link gw (fun i h e hi => by
        obtain ⟨y, _, q⟩ := marked_thread ours hi
        rw [q]; exact (marks_not ours).mpr (notW i e)) (fun j h hj hq => by
        obtain ⟨y, hy, q⟩ := marked_thread ours hj
        rw [q] at hq ⊢
        obtain ⟨y', hy', _, _, t⟩ := (marks_is ours).mp hq _ (Nat.le_refl _)
        rw [hy] at hy'; cases hy'; exact t) mw

theorem marked_all (g : S.Inv P) (u : S.Unmarked) (nw : ∀ j h, S.threads j = some h → h.waits = none) : ∀ k,
    (ours.at_ k).Inv P ∧ (ours.at_ k).Unmarked ∧ (marked ours k).Inv P
  | 0 => by
    have e := ours.begins
    have m : marks ours 0 = fun _ => false := by
      funext j; exact (marks_not ours).mpr fun fg => by
        obtain ⟨h, hh, hw, _⟩ := fg 0 (Nat.le_refl _)
        rw [e] at hh; rw [nw j h hh] at hw; cases hw
    unfold marked; rw [m, e, u.wear]; exact ⟨g, u, g⟩
  | k + 1 => by
    obtain ⟨a, c, d⟩ := marked_all g u nw k
    obtain ⟨a', c', d', _⟩ := mark_step ours a c d
    exact ⟨a', c', d'⟩

end Tasks

#print axioms Tasks.mark_step
#print axioms Tasks.marked_all
