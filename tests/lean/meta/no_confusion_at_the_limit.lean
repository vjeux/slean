/-!
spec 027 FR67: four commands of Lean's own tests at the least `maxRecDepth` that they need. `noConfusion`, which `inductive` makes, asks
with `mkEqHEq` whether two types are equal, and that reduces a matcher; what the engine then infers for the names alone counts for
nothing. A first version of these functions on the engine's terms needed a level more here.
-/

set_option maxRecDepth 11

inductive ListSplit : List α → Type _
  | split l₁ l₂ : ListSplit (l₁ ++ l₂)

inductive ListSplit' {α : Type u} : List α → Type u
  | split l₁ l₂ : ListSplit' (l₁ ++ l₂)

inductive Foo (α : Type) : Nat → Type where
  | a (v : α) : Foo α 0
  | b (n : α) (m : Nat) (v : Vector Nat m) : Foo α (2*m)

set_option maxRecDepth 12

inductive Parity : Nat -> Type
| even (n) : Parity (n + n)
| odd  (n) : Parity (Nat.succ (n + n))
