/-!
spec 036 FR14 (GitHub #40): `grind` compares the types of two functions that it found equal at `instances` transparency
before it takes their applications for congruent (v4.37.0's `hasSameTypeI`).
-/
def T := Nat → Nat
abbrev A := Nat → Nat
@[instance_reducible] def I := Nat → Nat
example (f : Nat → Nat) (g : T) (h : HEq f g) (a : Nat) : f a = g a := by grind
example (f : Nat → Nat) (g : A) (h : HEq f g) (a : Nat) : f a = g a := by grind
example (f : Nat → Nat) (g : I) (h : HEq f g) (a : Nat) : f a = g a := by grind
example (f : Nat → Nat) (g : T) (h : HEq f g) (a : Nat) : f a = g a := by
  first
    | grind
    | (cases h; trace "the other branch"; rfl)
example (f : Nat → Nat) (g : T) (h : f = g) (a : Nat) : f a = g a := by grind
example (f g : T) (h : f = g) (a : Nat) : f a = g a := by grind
example (f : Nat → Nat → Nat) (g : Nat → T) (h : HEq f g) (a b : Nat) : f a b = g a b := by
  first | grind | (cases h; trace "the other branch"; rfl)
example (f : Nat → Nat) (g : T) (h : HEq f g) (a b : Nat) (hab : a = b) : f a = g b := by
  first | grind | (cases h; cases hab; trace "the other branch"; rfl)
def D (α : Type) := α → α
example (f : D Nat) (g : Nat → Nat) (h : HEq f g) (x y : Nat) (hx : x = y) : HEq (f x) (g y) := by
  first | grind | (cases h; cases hx; trace "the other branch"; rfl)
