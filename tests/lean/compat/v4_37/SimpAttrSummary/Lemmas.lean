import SimpAttrSummary.Attr

/-! Lemmas tagged with `summary_simps` in a module that `simp_attr_summary.lean` imports. -/

def double (n : Nat) : Nat := n + n

@[summary_simps] theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double; omega

@[summary_simps] theorem zero_add' (n : Nat) : 0 + n = n := Nat.zero_add n
