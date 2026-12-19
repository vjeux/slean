import Lean
open Lean Meta

/-! Simp.mkCongrSimp? against Lean: with `congrConsts` (the default) simp uses the reserved
`f.congr_simp` theorem of a constant (realized once, traced as a global), and with
`congrConsts := false` it builds the congruence theorem in place. -/

def foo (n : Nat) (_h : n > 0) : Nat := n - 1

set_option trace.congr.thm true in
example (a b : Nat) (h : a = b) (p : a > 0) : foo a p = foo b (h ▸ p) := by
  simp [h]

example (a b : Nat) (h : a = b) (p : a > 0) : foo a p = foo b (h ▸ p) := by
  simp (config := { congrConsts := false }) [h]

#check @foo.congr_simp
theorem uses (a b : Nat) (h : a = b) (p : a > 0) : foo a p = foo b (h ▸ p) := by
  simp [h]
#print axioms uses
