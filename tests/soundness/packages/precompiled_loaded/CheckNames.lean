import NamedTwo
/-! A C name is the calling library's own function, else the one of the libraries loaded that has it. -/
theorem right : (viaOne 0, viaTwo 0, viaAhead 0) = (1, 500, 7) := by native_decide
#print axioms right
