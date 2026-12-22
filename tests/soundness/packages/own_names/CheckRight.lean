prelude
import Own

/-! What the functions of `Own` give, from the library's code. -/
theorem gcd : Eq (Nat.beq (useGcd 6 7) 18446744073709551622) true := by native_decide
theorem xor : Eq (Nat.beq (useXor 6 7) 18446744073709551622) true := by native_decide
theorem land : Eq (Nat.beq (useLand 6 7) 18446744073709551622) true := by native_decide
theorem lor : Eq (Nat.beq (useLor 6 7) 18446744073709551622) true := by native_decide
theorem shl : Eq (Nat.beq (useShl 6 7) 18446744073709551622) true := by native_decide
theorem shr : Eq (Nat.beq (useShr 6 7) 18446744073709551622) true := by native_decide
theorem byte : Eq (Nat.beq (useGet ByteArray.empty 1 5).toBitVec.toNat 77) true := by native_decide
theorem five_is : Eq (Nat.beq (useFive 1) 18446744073709551622) true := by native_decide
