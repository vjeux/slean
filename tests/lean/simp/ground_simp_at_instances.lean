/-!
spec 027 FR27: `simp (ground := true)` doesn't look at instances. Where the function has a congruence theorem with an equation for one, as the constructor of a class with a
parent has, Lean asks for a result that isn't there, reports the index and says that the default term's constant is unknown.
-/
class C (α : Type) where c : α
instance iN : C Nat := ⟨3⟩
instance iN2 : C Nat := ⟨3⟩
def g (i : C Nat) (n : Nat) (h : n = n) : Nat := n + i.c
def k (n : Nat) (i : C Nat) (h : n = n) : Nat := n + i.c
def k2 (n : Nat) (i : C Nat) (m : Nat) (h : n = n) : Nat := n + i.c + m
def onlyI (i : C Nat) (h : i.c = i.c) : Nat := i.c
theorem zz (n : Nat) : n + 0 = n := rfl
theorem yy (n : Nat) : n * 1 = n := Nat.mul_one n
theorem inst : iN = iN2 := rfl
example (P : Nat → Prop) (n : Nat) (h : P (g iN n rfl)) : P (g iN (n + 0) rfl) := by simp (ground := true); exact h
example (P : Nat → Prop) (n : Nat) (h : P (g iN n rfl)) : P (g iN (n * 1) rfl) := by simp (ground := true) only [yy]; exact h
example (P : Nat → Prop) (n : Nat) (h : P (k n iN rfl)) : P (k (n * 1) iN rfl) := by simp (ground := true) only [yy]; exact h
example (P : Nat → Prop) (n m : Nat) (h : P (k2 n iN m rfl)) : P (k2 (n * 1) iN (m * 1) rfl) := by simp (ground := true) only [yy]; exact h
example (P : Nat → Prop) (n m : Nat) (h : P (k2 n iN m rfl)) : P (k2 n iN (m * 1) rfl) := by simp (ground := true) only [yy]; exact h
example (P : Nat → Prop) (n m : Nat) (h : P (k2 n iN m rfl)) : P (k2 (n * 1) iN m rfl) := by simp (ground := true) only [yy]; exact h
example (P : Nat → Prop) (h : P (onlyI iN2 rfl)) : P (onlyI iN rfl) := by simp (ground := true) only [inst]; exact h
example (P : Nat → Prop) (h : P (onlyI iN2 rfl)) : P (onlyI iN rfl) := by simp only [inst]; exact h
example (P : Nat → Prop) (n : Nat) (h : P (g iN2 n rfl)) : P (g iN (n * 1) rfl) := by simp only [yy, inst]; exact h
example (n : Nat) : g iN (n * 1) rfl = g iN n rfl := by simp (ground := true) [yy]
example (n m : Nat) : k2 (n * 1) iN (m * 1) rfl = k2 n iN m rfl := by simp (ground := true) [yy]
theorem t1 (n m : Nat) : k2 (n * 1) iN (m * 1) rfl = k2 n iN m rfl := by simp (ground := true) [yy]
#print t1
#print axioms t1
class D (α : Type) extends C α where
  n : Nat
  h : n = n
class E (α : Type) extends C α where
  n : Nat
  m : Nat
  h : n + m = n + m
example (P : D Nat → Prop) (n : Nat) (h : P (@D.mk Nat iN n rfl)) : P (@D.mk Nat iN (n * 1) rfl) := by simp only [yy]; exact h
example (P : D Nat → Prop) (n : Nat) (h : P (@D.mk Nat iN n rfl)) : P (@D.mk Nat iN (n * 1) rfl) := by simp (ground := true) only [yy]; exact h
example (P : E Nat → Prop) (n m : Nat) (h : P (@E.mk Nat iN n m rfl)) : P (@E.mk Nat iN (n * 1) (m * 1) rfl) := by simp (ground := true) only [yy]; exact h
example (P : E Nat → Prop) (n m : Nat) (h : P (@E.mk Nat iN n m rfl)) : P (@E.mk Nat iN n (m * 1) rfl) := by simp (ground := true) only [yy]; exact h
example (P : E Nat → Prop) (n m : Nat) (h : P (@E.mk Nat iN n m rfl)) : P (@E.mk Nat iN (n * 1) m rfl) := by simp (ground := true) only [yy]; exact h
theorem t (n m : Nat) : @E.mk Nat iN (n * 1) (m * 1) rfl = @E.mk Nat iN n m rfl := by simp (ground := true) only [yy]
#print axioms t
