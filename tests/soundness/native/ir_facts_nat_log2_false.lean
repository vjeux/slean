-- slean-ir facts: Nat.log2 is unbounded on arbitrary Nat (`Nat.log2 (1 <<< 200) = 200`, not <= 127)
def spinLog2 (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => spinLog2 n k (acc + (127 - Nat.log2 n))

theorem bad_log2 : spinLog2 (1 <<< 200) 5000 0 ≠ 0 := by native_decide
#print axioms bad_log2
