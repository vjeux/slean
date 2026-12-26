module
import Of.Stated.T
-- says: (kernel) 'one' can be two constants: the module Of.Stated.T names one that it doesn't hand on, and this file has one. If it's the same one, `public import` the module that declares it in Of.Stated.T
/-! A theorem's statement names what isn't handed on, and this file declares another constant of the name. -/
public def one : Nat := 2
theorem bad : False := by have h : one = 1 := t; exact absurd h (by decide)
