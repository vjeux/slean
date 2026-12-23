import Apart.Externs
import Apart.Defines
/-! Here each of the two has a shared library of its own. -/
theorem Apart.inside : (Apart.add 1, Apart.twice 1) = (41, 81) := by native_decide
