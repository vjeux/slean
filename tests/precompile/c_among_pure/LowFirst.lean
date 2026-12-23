import CallsLow
import TakesLow
import Plain
/-! The linker gives `CallsLow` the first function of the name, which is `low`. -/
theorem values : (low 1, viaLow 1, takesLow 1, plain 1) = (4, 8, 7001, 2) := by native_decide
