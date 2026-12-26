module
public import Of.Realized.Kind
public theorem two (k : Kind) (h : isA k = true) : k = .a := by unfold isA at h; split at h <;> simp_all
