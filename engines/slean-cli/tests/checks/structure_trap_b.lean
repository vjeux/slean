import Lean
structure f where
  b : Nat
  a : Nat := b * 2
  c : Bool := true
deriving DecidableEq, Repr
@[ext] structure g where (x y : Nat)
theorem bad0 (p q : f) (h : p.a = q.a) (h' : p.b = q.b) : p = q := by cases p; cases q; simp_all
theorem bad1 (p q : g) (h : p.x = q.x) : p = q := g.ext h
theorem bad2 (a b c d e e') : (f.mk a b e = f.mk c d e') = (a = c ∧ b = d) := by simp only [f.mk.injEq]
