-- #6: huge Nat.shiftLeft in elaborator must fail fast without hanging
theorem badShift : (1 <<< 1000000000000) = 0 := rfl
