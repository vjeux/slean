import Hidden

/-! Each `wrong` is what comes out where the C function of the name is called in the place of the runtime's; nobody outside of the library sees its C functions. -/
theorem wrongGcd : Hidden.gcd 12 18 = 778 := by native_decide
theorem contradiction : False := absurd wrongGcd (by decide +kernel)
theorem wrongMul : Hidden.mul 12345678901234 98765432109876 = 778 := by native_decide
theorem wrongAppend : Hidden.append "a" "b" = "a" := by native_decide
theorem wrongPop : Hidden.pop #[1, 2, 3] = 4 := by native_decide
theorem wrongPush : Hidden.push "ab" = 3 := by native_decide
theorem wrongWord : Hidden.word (2 ^ 70 + 4) = 777 := by native_decide
theorem wrongLt : Hidden.lt "a" "b" = 1 := by native_decide
theorem right : (Hidden.gcd 12 18, Hidden.mul 12345678901234 98765432109876, Hidden.append "a" "b", Hidden.pop #[1, 2, 3], Hidden.push "ab", Hidden.word (2 ^ 70 + 4), Hidden.lt "a" "b") =
  (7, 1219326311370155158039986985, "ab", 3, 4, 5, 2) := by native_decide
#print axioms wrongGcd
#print axioms contradiction
#print axioms wrongMul
#print axioms wrongAppend
#print axioms wrongPop
#print axioms wrongPush
#print axioms wrongWord
#print axioms wrongLt
#print axioms right
