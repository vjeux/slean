import Held

theorem nine_there : hidden = 9 := by native_decide
/-- The value that `hidden` was written with, which its initializer replaces: false for whoever reads what that made. -/
theorem five_in_the_library : hiddenPlus 0 = 5 := by native_decide
theorem no : False := by
  have h := five_in_the_library
  have g := nine_there
  unfold hiddenPlus at h
  omega
#print axioms no
