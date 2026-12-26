module
public import Of.Realized.Both
import Of.Realized.Two
import Of.Realized.Uses
/-! Once more: `Of.Realized.Uses` is built before this is asked. -/
public theorem own_again (k : Kind) (h : isA k = true) : k = .a := by unfold isA at h; split at h <;> simp_all
public theorem six_again (k : Kind) (h : isA k = true) : k = .a := (both k h).2
#print axioms own_again
#print axioms six_again
#print axioms own
