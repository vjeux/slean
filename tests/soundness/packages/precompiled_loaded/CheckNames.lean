import NamedTwo
/-! A C name is the calling library's own function, whichever other one has a function of that name. -/
theorem right : (viaOne 0, viaTwo 0) = (1, 500) := by native_decide
#print axioms right
