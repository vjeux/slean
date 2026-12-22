import Above
/-! Constants that are not objects, of a library `lean` has loaded, read by this file and by a library
loaded in memory. -/
#eval start.set 7
theorem small : (flag, byte, half, letter) = (true, 8, 16, 'A') := by native_decide
theorem large : (word, size, atStart) = (0x1122334455667788, 9, 5) := by native_decide
theorem floats : (toString real, toString single) = ("1.500000", "2.500000") := by native_decide
theorem above : valuesAbove 0 = (true, 8, 16, 'A', 0x1122334455667788, 9, 5) := by native_decide
theorem aboveFloats : floatsAbove 0 = "1.500000 2.500000" := by native_decide
/-- Read by code compiled just in time. -/
def sum (n : Nat) : Nat :=
  (List.range n).foldl (fun s _ => s + byte.toNat + word.toNat % 3 + atStart.toNat) 0
theorem hot : sum 20000 = 20000 * (8 + 0x1122334455667788 % 3 + 5) := by native_decide
#print axioms above
#print axioms hot
