import Nothing

/-- `first 0` asks a `T.a`; a compiler that went by the type `obj` read the constructor of a `T.b` out of it. -/
theorem boom : False :=
  absurd (show first 0 = true by native_decide) (by decide)

#print axioms boom
