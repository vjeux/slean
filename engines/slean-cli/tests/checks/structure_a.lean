import Lean
structure f where
  a : Nat
  b : Nat := a + 1
deriving DecidableEq, Repr
@[ext] structure g where (x y : Nat)
def mk1 : f := { a := 1 }
theorem t0 : mk1.b = 2 := by simp [mk1]
theorem t1 (p q : f) (h : p.a = q.a) (h' : p.b = q.b) : p = q := by cases p; cases q; simp_all
theorem t2 (p q : g) (h : p.x = q.x) (h' : p.y = q.y) : p = q := g.ext h h'
theorem t3 : (f.mk 1 2 = f.mk 1 2) := by decide
theorem t4 (a b c d) (h : f.mk a b = f.mk c d) : a = c := by injection h
theorem t5 (a b c d) : (f.mk a b = f.mk c d) = (a = c ∧ b = d) := by simp only [f.mk.injEq]
