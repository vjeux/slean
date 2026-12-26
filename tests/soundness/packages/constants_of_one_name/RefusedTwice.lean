module
public import Of.Twice.V2
import all Of.Twice.V1
-- says: (kernel) 'acc' can be two constants: the modules Of.Twice.V2 and Of.Twice.V1 each have one, and nothing shows that 'one' is one constant in both
/-! Both modules have the theorem `acc`, word for word, and Lean's import takes the two for one. -/
theorem named : Acc (fun (a b : Nat) => a < b) one := acc
