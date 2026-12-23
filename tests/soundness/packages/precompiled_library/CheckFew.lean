import Few

/-- `cube 3` is 18; a compiler that took `area`'s own variable for its third parameter answered 36. -/
theorem boom : False :=
  absurd (show cube 3 = 36 by native_decide) (by decide)

#print axioms boom
