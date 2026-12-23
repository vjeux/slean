import Behind
import CallsLow
/-! Shared libraries alone, and `CallsLow` gets another function as `low` than the one of `Low`: its definition runs. -/
theorem values : (low 1, viaLow 1, viaBehind 1, [1, 2].map viaLow) = (4, 8, 2, [8, 10]) := by native_decide
