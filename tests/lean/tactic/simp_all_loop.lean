/-!
spec 001 FR1 (same messages), spec 004 FR9: `simp_all`'s loop (`Lean.Meta.simpAll`). Each
hypothesis is simplified with the others and the result is re-added under a fresh id, the target
last, until nothing changes; the `Meta.Tactic.simp.all` trace shows every rewrite of an entry, and
`simp_all` with no progress fails with its own message.
-/

set_option trace.Meta.Tactic.simp.all true in
example (a b c : Nat) (h₁ : a = b + 0) (h₂ : b = c) (h₃ : c = 5) : a + 1 = 6 := by
  simp_all

set_option trace.Meta.Tactic.simp.all true in
example (p q : Prop) (hp : p) (hq : p → q) : q ∧ p := by
  simp_all

example (x : Nat) (h : x = x) : x = x := by
  simp_all

example (f : Nat → Nat) (h : ∀ n, f n = n + 1) (k : Nat) (hk : f k = 3) : k = 2 := by
  simp_all

example (x y : Nat) (h : x < y) : x < y := by
  simp_all

example (f : Nat → Nat) (h : f 0 = 1) : f 1 = 2 := by
  simp_all
