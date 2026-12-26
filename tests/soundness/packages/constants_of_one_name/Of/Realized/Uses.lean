module
public import Of.Realized.Both
import Of.Realized.Two
/-! The theorem that Lean made about `isA`: `Of.Realized.Two` is loaded, which has it, `Of.Realized.Three` isn't, which has it too, and this module
makes it once more. -/
public theorem six (k : Kind) (h : isA k = true) : k = .a := (both k h).1
public theorem again (k : Kind) (h : isA k = true) : k = .a := third k h
public theorem own (k : Kind) (h : isA k = true) : k = .a := by unfold isA at h; split at h <;> simp_all
