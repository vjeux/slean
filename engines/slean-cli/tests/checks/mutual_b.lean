import Lean
mutual
def f : Nat → Bool | 0 => false | n+1 => ! g n
def g : Nat → Bool | 0 => false | n+1 => ! f n
end
theorem t0 : f 4 = false := by simp [f, g]
theorem t1 (n) : f (n+1) = ! g n := by rw [f]
theorem t2 (n) : f (n+1) = ! g n := f.eq_2 n
