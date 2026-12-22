/-! Theorems that are each proved by an evaluation of some 530,000 terms, and share nothing else. -/

/-- The sum of the last two digits of `n` numbers, each made from the one before. -/
def digits : Nat → Nat → Nat → Nat
  | 0, _, sum => sum
  | n + 1, x, sum => digits n ((x * 1103 + 12345) % 65537) (sum + (x * 1103 + 12345) % 65537 % 100)

set_option maxRecDepth 100000
theorem digits_1 : digits 5000 1 0 = 248125 := by decide
theorem digits_2 : digits 5000 2 0 = 246162 := by decide
theorem digits_3 : digits 5000 3 0 = 246723 := by decide
theorem digits_4 : digits 5000 4 0 = 251548 := by decide
theorem digits_5 : digits 5000 5 0 = 249901 := by decide
theorem digits_6 : digits 5000 6 0 = 246497 := by decide
theorem digits_7 : digits 5000 7 0 = 247207 := by decide
theorem digits_8 : digits 5000 8 0 = 246529 := by decide
theorem digits_9 : digits 5000 9 0 = 244235 := by decide
theorem digits_10 : digits 5000 10 0 = 245696 := by decide
theorem digits_11 : digits 5000 11 0 = 243142 := by decide
theorem digits_12 : digits 5000 12 0 = 244733 := by decide
theorem digits_13 : digits 5000 13 0 = 243182 := by decide
theorem digits_14 : digits 5000 14 0 = 243803 := by decide
theorem digits_15 : digits 5000 15 0 = 247989 := by decide
theorem digits_16 : digits 5000 16 0 = 250239 := by decide
theorem digits_17 : digits 5000 17 0 = 247247 := by decide
theorem digits_18 : digits 5000 18 0 = 245155 := by decide
theorem digits_19 : digits 5000 19 0 = 249321 := by decide
theorem digits_20 : digits 5000 20 0 = 247594 := by decide
theorem digits_21 : digits 5000 21 0 = 246504 := by decide
theorem digits_22 : digits 5000 22 0 = 246023 := by decide
theorem digits_23 : digits 5000 23 0 = 244788 := by decide
theorem digits_24 : digits 5000 24 0 = 245493 := by decide
