/-!
Goal display (Lean/Meta/PPGoal.lean): hypotheses grouped by type, let-values and their
thresholds, `case` tags, and binders printed from local declarations (Lean/Meta/PPBinder.lean)
(spec 001 FR1/FR3, spec 004 FR9).
-/

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) (s : String) : a = c := by
  let x := a + b
  have y : Nat := 5
  trace_state
  exact h₁.trans h₂

example (a : Nat) : True := by
  let big := a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a
  trace_state
  trivial

set_option pp.showLetValues true in
example (a : Nat) : True := by
  let big := a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a
  trace_state
  trivial

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  trace_state
  all_goals assumption

theorem t (n : Nat) : n + 0 = n := by
  induction n with
  | zero => trace_state; rfl
  | succ k ih => trace_state; rfl

example (n : Nat) : n = n + 0 := by
  cases n
