-- spec 014 FR20: a declaration the parser recovers without its name (Lean declares it under the
-- anonymous name, the fast kernel's placeholder), then one after it.
theorem : True := by constructor

theorem after_the_anonymous_one : True := trivial

#print axioms after_the_anonymous_one
