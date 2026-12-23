import Held

#eval held.set 7
def sum (n : Nat) : UInt32 := Id.run do
  let mut s := 0
  for _ in [0:n] do s := s + atLoad + byte.toUInt32
  return s
theorem at_load : atLoad = 5 := by native_decide
theorem read_often : sum 200000 = 2800000 := by native_decide
theorem initialized : (byte, short, flag, letter, half == 2.5) = (9, 300, true, 'q', true) := by native_decide
#print axioms at_load
#print axioms read_often
#print axioms initialized
