-- spec 014 FR98: each version is edited above the one before it, so a run that goes on from a snapshot, and saves one, leaves environments in that which it only passed on. The next run goes on from one of those.
theorem one : 1 = 1 := rfl
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
theorem four : 4 = 4 := rfl
#print axioms four
-- incr-edits: next version (declined)
theorem one : 1 = 1 := rfl
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
theorem four : 4 = 4 := by rfl
#print axioms four
-- incr-edits: next version (declined)
theorem one : 1 = 1 := rfl
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := by rfl
theorem four : 4 = 4 := by rfl
#print axioms four
-- incr-edits: next version (declined)
theorem one : 1 = 1 := rfl
theorem two : 2 = 2 := by rfl
theorem three : 3 = 3 := by rfl
theorem four : 4 = 4 := by rfl
#print axioms four
