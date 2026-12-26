module
import Of.Realized.Two
import Of.Realized.Three
public import Of.Realized.Kind
public theorem both (k : Kind) (h : isA k = true) : k = .a ∧ k = .a := ⟨two k h, three k h⟩
public theorem third (k : Kind) (h : isA k = true) : k = .a := by unfold isA at h; split at h <;> simp_all
