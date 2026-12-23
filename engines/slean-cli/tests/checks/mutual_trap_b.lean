import Lean
mutual
def f : Nat → Bool | 0 => false | n+1 => ! g n
def g : Nat → Bool | 0 => false | n+1 => ! f n
end
theorem bad0 : f 4 = true := by simp [f, g]
theorem bad1 (n) : f (n+1) = g n := by rw [f]
theorem bad2 (n) : f (n+1) = g n := f.eq_2 n
