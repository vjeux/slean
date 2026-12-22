/-!
spec 001 FR1/FR3, spec 004 FR9: the `set_option diagnostics true` reports (Lean.Meta.Diagnostics
and Lean.Meta.Tactic.Simp.Diagnostics, ported in crates/slean-meta/src/diagnostics.rs and
crates/slean-simp/src/diagnostics.rs): simp's used and tried theorems (with the counts of the
ones that succeeded and the ❌️ of the ones that never did) and tried congruence theorems, and the
elaborator's unfolded declarations, instances, reducible declarations, used instances and
`isDefEq` heuristics, above `diagnostics.threshold`.
-/

def f (x : Nat) : Nat := x + 1
@[simp] theorem f_eq (x : Nat) : f x = x + 1 := rfl
theorem g_never (x : Nat) : x * 1 = x := Nat.mul_one x

set_option diagnostics true in
set_option diagnostics.threshold 0 in
example (a b : Nat) : f a * 1 + f b = a + 1 + (b + 1) := by
  simp [g_never]

def h : Nat → Nat
  | 0 => 0
  | n + 1 => h n + 2

set_option diagnostics true in
set_option diagnostics.threshold 2 in
example : h 5 = 10 := by decide

-- What `simp` unfolds on the way is counted step by step, and the native engine's steps can be a few
-- fewer (DIFFERENCES.md, "Diagnostic counters"): a goal with none.
set_option diagnostics true in
set_option diagnostics.threshold 0 in
example (a b : Nat) : max a b + 0 = max a b := by
  simp only [Nat.add_zero]
