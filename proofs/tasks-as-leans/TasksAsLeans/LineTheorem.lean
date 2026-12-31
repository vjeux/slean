import TasksAsLeans.Fair

/-!
# What the line's steps do official Lean's could

`line_as_official`: the middle of the proof, with `Line.lean`'s steps for the queue. `Theorem.lean` has the ring's.
-/

namespace Tasks
open LSt
variable {M L V : Type} {P : Prog M L V}

theorem start_abs (n : Nat) (mem : M) (main : L) : (Line.start n mem main : LSt M L V).abs P = Official.start n mem main := by
  rw [abs_empty (S := (Line.start n mem main : LSt M L V)) rfl]
  unfold raw
  simp only [Line.start, Official.start]
  congr 1
  funext i
  split <;> rfl

/-- **A fair run of the line's goes through what a fair run of official Lean's goes through.** -/
theorem line_as_official (n : Nat) (mem : M) (main : L) (ours : Run (LSt M L V) Line.Who (Line.start n mem main) (Line.moves P)) (fair : ours.Fair) :
    ∃ (theirs : Run (State M L V) Official.Who (Official.start n mem main) (Official.moves P)) (f : Nat → Nat), theirs.Fair ∧ Same ours theirs f := by
  have one : ∀ (i : Thr) (h : LTh L), (Line.start n mem main : LSt M L V).threads i = some h → h = { frames := [.runs none main] } := fun i h e => by
    simp only [Line.start] at e; split at e
    · cases e; rfl
    · cases e
  obtain ⟨c, B⟩ := both ours (start_inv n mem main) (fun j h e => by rw [one j h e]) (fun j h e => by rw [one j h e])
  have begins : c.st 0 = Official.start n mem main := by
    have e := ours.begins
    have m : marks ours 0 = fun _ => false := by
      funext j; exact (marks_not ours).mpr fun fg => by
        obtain ⟨h, hh, hw, _⟩ := fg 0 (Nat.le_refl _)
        rw [e] at hh; rw [one j h hh] at hw; cases hw
    have u : (Line.start n mem main : LSt M L V).Unmarked := fun j h e => by rw [one j h e]
    rw [B.st]; unfold marked; rw [m, e, u.wear, start_abs n mem main]
  have run : ∃ theirs : Run (State M L V) Official.Who (Official.start n mem main) (Official.moves P), theirs.Fair ∧ theirs.at_ = c.run.at_ := by
    rw [← begins]; exact ⟨c.run, B.fair fair, rfl⟩
  obtain ⟨theirs, fair', same⟩ := run
  -- the memory at the beginning of a piece, and the main thread
  have mem_ : ∀ k, (c.st k).mem = (ours.at_ k).mem := fun k => by
    rw [B.st]
    have m1 : ((marked ours k).abs P).mem = ((ours.at_ k).abs P).mem := (wear_abs (B.inv k) (B.invW k) (marks_there ours k) 0).1
    rw [m1]; exact locked_mem _
  refine ⟨theirs, c.pos, fair', rfl, fun k => Nat.le_of_lt (c.pos_lt k), fun m => ⟨m, c.le_pos m⟩, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · show (theirs.at_ (c.pos k)).mem = (ours.at_ k).mem
    rw [same]; exact (congrArg State.mem (c.at_pos k)).trans (mem_ k)
  · show ∃ m, _ ∧ _ ∧ (∀ n, _ → _ → (theirs.at_ n).mem = (ours.at_ k).mem) ∧ ∀ n, _ → _ → (theirs.at_ n).mem = (ours.at_ (k + 1)).mem
    rw [same, ← mem_ k, ← mem_ (k + 1)]
    exact c.between State.mem k (B.path k).mem
  · have at_ : theirs.at_ (c.pos k) = (marked ours k).abs P := by rw [same, ← B.st]; exact c.at_pos k
    show ((theirs.at_ (c.pos k)).threads 0).isNone = true ↔ ((ours.at_ k).threads 0).isNone = true
    rw [at_, abs_zero (B.invW k)]
    show (wearTh _ 0 ((ours.at_ k).threads 0)).isNone = true ↔ _
    unfold wearTh; cases (ours.at_ k).threads 0 <;> simp

end Tasks

#print axioms Tasks.line_as_official
