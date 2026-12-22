import Lean
structure f where
  b : Nat
  a : Nat := b * 2
  c : Bool := true
deriving DecidableEq, Repr
@[ext] structure g where (x : Nat)
def mk1 : f := { b := 1 }
theorem t0 : mk1.a = 2 := by simp [mk1]
theorem t1 (p q : f) (h : p.a = q.a) (h' : p.b = q.b) (h'' : p.c = q.c) : p = q := by cases p; cases q; simp_all
theorem t2 (p q : g) (h : p.x = q.x) : p = q := g.ext h
theorem t3 : ¬ (f.mk 1 2 true = f.mk 1 2 false) := by decide
theorem t5 (a b c d e e') : (f.mk a b e = f.mk c d e') = (a = c ∧ b = d ∧ e = e') := by simp only [f.mk.injEq]
