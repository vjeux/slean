import Across
/-- info: (6, 18, 6) -/
#guard_msgs in #eval (Across.triple 2, Across.nine 2, Dep.triple 2)
theorem values : (Across.triple 2, Across.nine 2, Dep.triple 2) = (6, 18, 6) := by native_decide
