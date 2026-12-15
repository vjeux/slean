/-! Natural number literals from 2^63 to 2^64 are big number objects in Lean and small ones in the
fast kernel's terms, as the kernel's arithmetic makes them: equal literals are one term (the kernel
soundness audit, Dec 14). -/

example : (9223372036854775808 : Nat) = 9223372036854775807 + 1 := rfl
example : (18446744073709551615 : Nat) = 18446744073709551614 + 1 := rfl
example : (18446744073709551615 : Nat) + 1 = 18446744073709551616 := rfl
theorem big_small : (9223372036854775808 : Nat) ≠ 9223372036854775807 := by decide
