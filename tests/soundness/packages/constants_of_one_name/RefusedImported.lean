module
import Of.Stated.T
import Of.Stated.Exposed
-- says: (kernel) 'one' can be two constants: the module Of.Stated.T names one that it doesn't hand on, and the module Of.Stated.Exposed has one. If it's the same one, `public import` the module that declares it in Of.Stated.T
/-! The same, with the other constant from an import. -/
theorem bad : False := by have h : one = 1 := t; exact absurd h (by decide)
