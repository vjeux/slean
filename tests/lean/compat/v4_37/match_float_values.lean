/-!
spec 036 FR3: Lean v4.37.0's `match` compiler on `Float`/`Float32` value patterns. Literals that
denote the same value (`5` and `5.0`) are one case (`Match.unifyFloatValues` over
`Meta.normMatchValue`, which compares bit patterns as the `DecidableEq` instances do), so a later
alternative for the same value is redundant (Lean v4.36 accepted it). The equations' overlap
hypotheses between distinct float literals are discharged without unfolding the float model
(`MVarId.closeIfDistinctFloatLits`, from `Match.SimpH` and `Match.SolveOverlap`).
-/

def f : Float → Nat
  | 5 => 1
  | 2.5 => 3
  | _ => 4

/-- info: 1 -/
#guard_msgs in #eval f 5.0

/-- info: 3 -/
#guard_msgs in #eval f 2.5

/-- info: 4 -/
#guard_msgs in #eval f 7

/--
error: Redundant alternative: Any expression matching
  5.0
will match one of the preceding alternatives
-/
#guard_msgs in
def f2 : Float → Nat
  | 5 => 1
  | 5.0 => 2
  | _ => 4

/--
error: Redundant alternative: Any expression matching
  1.0
will match one of the preceding alternatives
-/
#guard_msgs in
def g2 : Float32 → Nat
  | 1 => 10
  | 1.0 => 20
  | _ => 30

def g : Float32 → Nat
  | 1 => 10
  | 0.5 => 20
  | _ => 30

/-- info: 10 -/
#guard_msgs in #eval g 1.0

/-- info: 20 -/
#guard_msgs in #eval g 0.5

theorem f_two_point_five : f 2.5 = 3 := by simp [f]

theorem f_other (x : Float) (h1 : x ≠ 5) (h2 : x ≠ 2.5) : f x = 4 := by
  unfold f; split <;> simp_all

/--
info: f.match_1.splitter : (motive : Float → Sort u_1) →
  (x : Float) →
    (Unit → motive 5) → (Unit → motive 2.5) → ((x : Float) → (x = 5 → False) → (x = 2.5 → False) → motive x) → motive x
-/
#guard_msgs in #check @f.match_1.splitter
