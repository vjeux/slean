/-!
spec 027 FR44: the native engines type a constant Meta's environment has and its kernel
environment lacks by its signature, as `inferType` does (`getConstVal`). `f_eq`'s proof fails (an
internal exception from its `where` clause), so `find?` has it as `theorem f_eq : sorry := sorry`
while its signature keeps its statement: `simp [f_eq]` uses the statement, and the kernel then
reports the constant it never received.
-/

def f (n : Nat) : Nat := n

theorem f_eq (n : Nat) : f n = n := by
  exact loop n
where
  lo omega op (n : Nat) : f n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rfl

theorem g (n : Nat) (h : f n = 0) : n = 0 := by
  simp [f_eq] at h
  exact h
