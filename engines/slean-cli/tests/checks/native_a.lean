def helper (n : Nat) : Nat := n * 2 + 1
def sum (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do s := s + helper i
  return s
theorem value : sum 5000 = 25000000 := by native_decide
#eval helper 20
