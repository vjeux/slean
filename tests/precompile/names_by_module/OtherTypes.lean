module
public import By.R
public meta import By.R
/-! `By.R` has an `h` and a `k` of its own, and `By.Q`, which it imports, runs `By.P`'s: those have other parameters and
other types, so code that calls the one can't call the other. Asked once, and often enough to be compiled. -/
#guard By.sumH 5 == 55
#guard By.sumK 5 == 40
#guard By.sumH 30000 == 204
#guard By.sumK 30000 == 839
public theorem ran : By.sumH 5 = 55 ∧ By.sumK 5 = 40 := by native_decide
