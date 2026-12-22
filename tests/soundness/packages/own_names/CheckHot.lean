prelude
import Own

theorem xor : Eq (Nat.beq (wrongXor 5000) 0) true := by native_decide
theorem shr : Eq (Nat.beq (wrongShr 5000) 0) true := by native_decide
theorem byte : Eq (Nat.beq (wrongByte 5000) 0) true := by native_decide
theorem five_is : Eq (Nat.beq (wrongFive 5000) 0) true := by native_decide
