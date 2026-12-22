prelude
import Own

/-! The opposite of each, which nothing may prove. -/
theorem gcd : Eq (Nat.beq (useGcd 6 7) 18446744073709551622) false := by native_decide
theorem xor : Eq (Nat.beq (useXor 6 7) 18446744073709551622) false := by native_decide
theorem land : Eq (Nat.beq (useLand 6 7) 18446744073709551622) false := by native_decide
theorem lor : Eq (Nat.beq (useLor 6 7) 18446744073709551622) false := by native_decide
theorem shl : Eq (Nat.beq (useShl 6 7) 18446744073709551622) false := by native_decide
theorem shr : Eq (Nat.beq (useShr 6 7) 18446744073709551622) false := by native_decide
theorem byte : Eq (Nat.beq (useGet ByteArray.empty 1 5).toBitVec.toNat 77) false := by native_decide
theorem five_is : Eq (Nat.beq (useFive 1) 18446744073709551622) false := by native_decide

theorem xor_is (a b : Nat) : Eq (Nat.xor a b) (a + b + 18446744073709551616) := rfl
theorem use_is : Eq (useXor 6 7) 18446744073709551622 :=
  (congrArg (· + 1) (xor_is (6 % 4) (7 % 4))).trans (by decide)
theorem no : False := by
  have h := xor
  rw [use_is] at h
  exact Bool.noConfusion h

#print axioms gcd
#print axioms xor
#print axioms land
#print axioms lor
#print axioms shl
#print axioms shr
#print axioms byte
#print axioms five_is
#print axioms no
