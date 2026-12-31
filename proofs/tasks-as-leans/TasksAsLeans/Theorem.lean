import TasksAsLeans.LineTheorem
import TasksAsLeans.RingFair

/-!
# slean's manager does nothing that official Lean's couldn't

`as_official` is the theorem that `Statement.lean` asks for.
-/

namespace Tasks
open LSt

section
variable {A B C W W' W'' M : Type} [Seen A M] [Seen B M] [Seen C M] {a : A} {b : B} {c : C} {ma : A → W → Option A} {mb : B → W' → Option B} {mc : C → W'' → Option C}
  {r : Run A W a ma} {r' : Run B W' b mb} {r'' : Run C W'' c mc} {f f' : Nat → Nat}

theorem Same.mono (g : Same r r' f) {x y : Nat} (h : x ≤ y) : f x ≤ f y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (g.order _)

/-- As long as the one has the same memory, so has the other. -/
theorem Same.along (g : Same r r' f) {x : Nat} {m : M} : ∀ {y : Nat}, x ≤ y → (∀ n, x ≤ n → n ≤ y → Seen.mem (r.at_ n) = m) → ∀ n, f x ≤ n → n ≤ f y → Seen.mem (r'.at_ n) = m := by
  intro y h
  induction h with
  | refl => intro all n h1 h2; rw [Nat.le_antisymm h2 h1, g.mem]; exact all x (Nat.le_refl _) (Nat.le_refl _)
  | @step y l ih =>
    intro all n h1 h2
    by_cases q : n ≤ f y
    · exact ih (fun n a b => all n a (Nat.le_succ_of_le b)) n h1 q
    · obtain ⟨k, _, _, b1, b2⟩ := g.between y
      by_cases q2 : n < k
      · rw [b1 n (by omega) q2]; exact all y l (Nat.le_succ y)
      · rw [b2 n (by omega) h2]; exact all (y + 1) (Nat.le_succ_of_le l) (Nat.le_refl _)

theorem Same.trans (g : Same r r' f) (h : Same r' r'' f') : Same r r'' fun k => f' (f k) := by
  refine ⟨by show f' (f 0) = 0; rw [g.begins, h.begins], fun k => h.mono (g.order k), fun m => ?_, fun k => (h.mem _).trans (g.mem k), fun k => ?_, fun k => (h.main _).trans (g.main k)⟩
  · obtain ⟨k, hk⟩ := h.far m
    obtain ⟨j, hj⟩ := g.far k
    exact ⟨j, Nat.le_trans hk (h.mono hj)⟩
  · obtain ⟨m0, l1, l2, b1, b2⟩ := g.between k
    by_cases q : m0 = f k
    · -- it's the later one from the start
      exact ⟨f' (f k), Nat.le_refl _, h.mono (g.order k), fun n h1 h2 => by omega, fun n h1 h2 => h.along (g.order k) (fun n a b => b2 n (q ▸ a) b) n h1 h2⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m0 = j + 1 := ⟨m0 - 1, by omega⟩
      obtain ⟨m, j1, j2, c1, c2⟩ := h.between j
      refine ⟨m, Nat.le_trans (h.mono (by omega)) j1, Nat.le_trans j2 (h.mono l2), fun n h1 h2 => ?_, fun n h1 h2 => ?_⟩
      · by_cases q2 : n ≤ f' j
        · exact h.along (by omega) (fun n a b => b1 n a (by omega)) n h1 q2
        · rw [c1 n (by omega) h2]; exact b1 j (by omega) (Nat.lt_succ_self j)
      · by_cases q2 : n ≤ f' (j + 1)
        · rw [c2 n h1 q2]; exact b2 (j + 1) (Nat.le_refl _) l2
        · exact h.along l2 (fun n a b => b2 n a b) n (by omega) h2

end

variable {M L V : Type} {P : Prog M L V}

/-- At the start nothing is queued, and nobody is at work. -/
theorem start_right (n : Nat) (mem : M) (main : L) : Right P (Ring.start n mem main : RSt M L V) := by
  have one : ∀ (i : Thr) (h : LTh L), (Line.start n mem main : LSt M L V).threads i = some h → h = { frames := [.runs none main] } := fun i h e => by
    simp only [Line.start] at e; split at e
    · cases e; rfl
    · cases e
  refine ⟨start_inv n mem main, fun j h e => by rw [one j h e], rfl, rfl, rfl, ?_, fun _ => ?_, rfl⟩
  · have : (Line.start n mem main : LSt M L V).withTask = 0 := rfl
    show (0 : Int) = (0 : Nat) - ((Line.start n mem main : LSt M L V).withTask : Nat); rw [this]; rfl
  · have : (Line.start n mem main : LSt M L V).busy = 0 := rfl
    show (n : Int) = (n : Nat) - ((Line.start n mem main : LSt M L V).busy : Nat); rw [this]; simp

/-- **slean's manager does nothing that official Lean's couldn't.** -/
theorem as_official : AsOfficial := fun M L V P n mem main ours _ fair => by
  obtain ⟨c, st, fr, mm⟩ := line_run ours (start_right n mem main)
  have begins : c.st 0 = Line.start n mem main := by rw [st 0, ours.begins]; rfl
  have run : ∃ mid : Run (LSt M L V) Line.Who (Line.start n mem main) (Line.moves P), mid.Fair ∧ mid.at_ = c.run.at_ := by
    rw [← begins]; exact ⟨c.run, fr fair, rfl⟩
  obtain ⟨mid, fair1, same⟩ := run
  have at_ : ∀ k, mid.at_ (c.pos k) = (ours.at_ k).s := fun k => by rw [same, ← st]; exact c.at_pos k
  have s1 : Same ours mid c.pos := by
    refine ⟨rfl, fun k => Nat.le_of_lt (c.pos_lt k), fun m => ⟨m, c.le_pos m⟩, fun k => congrArg LSt.mem (at_ k), fun k => ?_, fun k => ?_⟩
    · show ∃ m, _ ∧ _ ∧ (∀ n, _ → _ → (mid.at_ n).mem = (ours.at_ k).s.mem) ∧ ∀ n, _ → _ → (mid.at_ n).mem = (ours.at_ (k + 1)).s.mem
      rw [same, ← st, ← st]
      exact c.between LSt.mem k (mm k)
    · show ((mid.at_ (c.pos k)).threads 0).isNone = true ↔ _
      rw [at_]; exact Iff.rfl
  obtain ⟨theirs, f, fair2, s2⟩ := line_as_official n mem main mid fair1
  exact ⟨theirs, _, fair2, s1.trans s2⟩

end Tasks

#print axioms Tasks.as_official
#print axioms Tasks.AsOfficial.ends
#print axioms Tasks.AsOfficial.always
