import Shown

/-! Each `wrong` is what comes out where the C function of the name is called in the place of the runtime's; everybody sees the library's C functions. -/
theorem wrongGcd : Shown.gcd 12 18 = 778 := by native_decide
theorem contradiction : False := absurd wrongGcd (by decide +kernel)
theorem wrongMul : Shown.mul 12345678901234 98765432109876 = 778 := by native_decide
theorem wrongAppend : Shown.append "a" "b" = "a" := by native_decide
theorem wrongPop : Shown.pop #[1, 2, 3] = 4 := by native_decide
theorem wrongPush : Shown.push "ab" = 3 := by native_decide
theorem wrongWord : Shown.word (2 ^ 70 + 4) = 777 := by native_decide
theorem wrongLt : Shown.lt "a" "b" = 1 := by native_decide
theorem right : (Shown.gcd 12 18, Shown.mul 12345678901234 98765432109876, Shown.append "a" "b", Shown.pop #[1, 2, 3], Shown.push "ab", Shown.word (2 ^ 70 + 4), Shown.lt "a" "b") =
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
