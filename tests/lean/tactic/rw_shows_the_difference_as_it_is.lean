/-!
spec 036 FR5: `rw`'s message where it finds no instance of the pattern. It shows both terms with as many explicit arguments as they
need to look different (`addPPExplicitToExposeDiff`), and whether two arguments differ is asked under the configuration around the
`rw` up to v4.35.0 (`Lean/Meta/Tactic/Rewrite.lean`), under `rw`'s own from v4.36.0 on.
-/
class C where x : Nat
instance i1 : C := ⟨1⟩
def i2 : C := ⟨1⟩
@[reducible] def i3 : C := ⟨1⟩
def R [C] : Prop := C.x = 1
theorem r2 : @R i2 = True := by simp [R, C.x, i2]
theorem r3 : @R i3 = True := by simp [R, C.x, i3]
example : @R i1 := by rw [r2]
example : @R i1 := by rw [r3]
example : @R i1 := by rw (config := { transparency := .default }) [r2]
example : @R i1 := by rw (config := { transparency := .none }) [r3]
example : @R i1 := by rw (config := { transparency := .reducible }) [r3]
example : @R i1 := by rw (config := { transparency := .instances }) [r2]
def two : Nat := 2
def S {n : Nat} : Prop := n = n
theorem s2 : @S 2 = True := by simp [S]
example : @S two := by rw [s2]
example : @S (1 + 1) := by rw [s2]
example : @S (Nat.succ 1) := by rw [s2]
example (a : Nat) (h : ∀ x : Nat, @S (x + 1) = True) : @S (Nat.succ a) := by rw [h]
example (a : Nat) (h : ∀ x : Nat, @S (x + 1) = True) : @S (Nat.succ a) := by rw (config := { offsetCnstrs := false }) [h]
example (a : Nat) (h : ∀ x : Nat, @S (x + 1) = True) : @S (a.succ.succ) := by rw (config := { offsetCnstrs := false, transparency := .none }) [h]
def T {n : Nat} (m : Nat) : Prop := n = m
theorem t2 : @T 2 2 = True := by simp [T]
example : @T two two := by rw [t2]
example : @T two 2 := by rw [t2]
example : @T 2 two := by rw [t2]
example : @T two 3 := by rw [t2]
set_option pp.explicit true in
example : @T two 2 := by rw [t2]
