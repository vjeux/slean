import Apart
/-- info: (41, 81) -/
#guard_msgs in #eval (Apart.add 1, Apart.twice 1)
theorem values : (Apart.add 1, Apart.twice 1) = (41, 81) := by native_decide
