import Order

/-! The library's code reads what the initializers made, also where a closed term or another constant reads it. (The numbers are
stock Lean's.) -/

theorem numbers : (number, withClosed 0, closedList 1, closedText 2, afterIt, readsAfter 3) =
    (9, 18, [1, 9, 18, 36], "218!", 19, 22) := by native_decide
theorem unboxed : (word, aFlag, aByte, aLetter, size) = (0xfedcba9876543210, true, 200, 'q', 12345678) := by native_decide
theorem all_zero : all 0 =
  "9 18 [0, 9, 18, 36] 018! 19 19 | " ++
  "18364758544493064720 0.000000 false 18364758544493064720 2.500000 false false 200 q 0.250000 12345678 (18364758544493064722, (11.000000, true))" := by native_decide
theorem all_one : all 1 =
  "10 19 [1, 9, 18, 36] 118! 19 20 | " ++
  "18364758544493064721 2.500000 true 18364758544493064721 3.500000 false false 201 q 0.250000 12345679 (18364758544493064723, (11.000000, true))" := by native_decide
#print axioms all_one
