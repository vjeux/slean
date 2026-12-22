/-!
spec 027 FR21: rewrites answered by the native question under a trace option and under
diagnostics: the traces of the rewrite's `isDefEq`s (kabstract's candidates, the motive's
dependence test) and of its instance searches, and the unfoldings diagnostics count, printed as
the reference prints them.
-/

def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double; omega

example (a b : Nat) (h : a = b) : a + 0 = b + 0 := by
  set_option trace.Meta.isDefEq true in
  rw [h]

example (a : Nat) : double a + double a = 2 * a + 2 * a := by
  set_option trace.Meta.isDefEq true in
  rw [double_eq]

example (a b : Nat) (h : a + b = b + a) : (a + b) * 1 = (b + a) * 1 := by
  set_option trace.Meta.synthInstance true in
  set_option trace.Meta.isDefEq true in
  rw [h]

theorem add_zero_eq {α : Type} [Add α] [Zero α] (h : ∀ x : α, x + 0 = x) (x : α) :
    x + 0 = x := h x

example (a : Nat) : double (a + 0) = double a := by
  set_option diagnostics true in
  set_option diagnostics.threshold 0 in
  rw [add_zero_eq Nat.add_zero]

example (f : Nat → Nat) (a : Nat) (h : a = 0) : f a = f 0 := by
  set_option trace.Meta.isDefEq true in
  rw [Nat.add_comm] at h

example (a b : Nat) (h : a = b) : b + 1 = a + 1 := by
  set_option trace.Meta.isDefEq true in
  rw [← h]

example (p q : Prop) (h : p ↔ q) (hq : q) : p := by
  set_option trace.Meta.isDefEq true in
  rw [h]
  exact hq

example (a b : Nat) (h : a = b) (h2 : a + 1 = 2) : b + 1 = 2 := by
  set_option trace.Meta.isDefEq true in
  rw [h] at h2
  exact h2

example (a b : Nat) (h : a = b) : b = b := by
  set_option trace.Meta.isDefEq true in
  rw [h]
