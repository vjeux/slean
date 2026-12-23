import Fits
theorem once : (Fits.same true true, Fits.code 'a', Fits.xor 5 3) = (true, 97, 6) := by native_decide
theorem sum : Fits.add (α := Nat) (fun _ => trivial) (2 ^ 64) 5 = 18446744073709551621 := by native_decide
theorem other : (Fits.empty "", Fits.empty "a", Fits.floor 2.5 == 2) = (true, false, true) := by native_decide
theorem loop : Fits.loop 20000 = 21066 := by native_decide
theorem big : Fits.lessOften 20000 true = false := by native_decide
#print axioms once
#print axioms sum
#print axioms other
#print axioms loop
#print axioms big
