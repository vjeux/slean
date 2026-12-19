/-!
`casesOnStuckLHS` (Lean/Meta/Tactic/CasesOnStuckLHS.lean) runs `cases` on the variable an
equation's left-hand side is stuck on. `matchEqHEqLHS?` returns `(α, lhs)`, so the left-hand side
is the pair's second component. When the Rust port took the first component (the type), the
equation theorems of a `match` with overlapping patterns failed to generate, and `split` failed
on such a `match`.

spec 001 FR1: same messages.
-/

example (n : Nat) : (match n, n + 1 with | 0, _ => 0 | _, 0 => 1 | k+1, _ => k) ≤ n := by
  split <;> omega

def f : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 1
  | k+1, m+1 => k + m

example (a : Nat) : f (a + 1) 0 = 1 := by
  simp [f]
