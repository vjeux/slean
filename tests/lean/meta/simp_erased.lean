/-! Simp's rewrite? skips erased theorems (its private `inErasedSet`), against Lean: a lemma
erased with `-`, the same lemma kept, and an erased `@[simp]` attribute. -/

def double (n : Nat) : Nat := n + n
@[simp] theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega

example (n : Nat) : double n = 2 * n := by simp
example (n : Nat) : double n = 2 * n := by
  fail_if_success simp [-double_eq]
  exact double_eq n
example (n : Nat) : double (n + 0) = 2 * n := by simp only [Nat.add_zero, double_eq]
attribute [-simp] double_eq
example (n : Nat) : double n = 2 * n := by
  fail_if_success simp
  simp [double_eq]
