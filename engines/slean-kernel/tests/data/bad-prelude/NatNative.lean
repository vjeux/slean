/-! Positive control for spec 014 FR63 and FR64: Lean v4.36.0's own `Nat` operations stay native
in the kernel, and its `String` types literals. Each theorem needs its operation computed on
numerals far past what unfolding the definition reaches. -/

theorem add_big : 2^64 + 2^64 = 2^65 := rfl
theorem sub_big : 2^90 - 2^89 = 2^89 := rfl
theorem mul_big : 2^60 * 2^60 = 2^120 := rfl
theorem pow_big : 2^100 % 7 = 2 := rfl
theorem gcd_big : Nat.gcd (2^80) (6^40) = 2^40 := rfl
theorem div_big : (10^30) / (10^15) = 10^15 := rfl
theorem beq_big : Nat.beq (2^90) (2^90) = true := rfl
theorem ble_big : Nat.ble (2^90) (2^91) = true := rfl
theorem land_big : Nat.land (2^70 + 5) 7 = 5 := rfl
theorem lor_big : Nat.lor (2^70) 1 = 2^70 + 1 := rfl
theorem xor_big : Nat.xor (2^70 + 3) (2^70) = 3 := rfl
theorem shl_big : Nat.shiftLeft 1 100 = 2^100 := rfl
theorem shr_big : Nat.shiftRight (2^100) 99 = 2 := rfl
def str_lit : String := "abc"
