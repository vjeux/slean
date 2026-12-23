/-!
spec 023 FR83: instances found through other instances and output parameters, local instances, a query inside a query
whose goal has a metavariable of the enclosing one next to closed ones, coercions, and goals asked again after a scoped
`reducible` attribute changes their discrimination tree keys.
-/

class Inhabit (α : Type) where
  x : α

instance : Inhabit Nat := ⟨0⟩
instance [Inhabit α] [Inhabit β] : Inhabit (α × β) := ⟨(Inhabit.x, Inhabit.x)⟩
instance [Inhabit α] : Inhabit (List α) := ⟨[Inhabit.x]⟩

example : Inhabit (Nat × List (Nat × Nat)) := inferInstance
example (α : Type) [Inhabit α] : Inhabit (List α × Nat) := inferInstance

example (a b : Nat) : a + b * 2 = b * 2 + a := Nat.add_comm _ _
example (n : Nat) (i : Int) : Int := n + i
example (xs : List Nat) : xs ++ [] = xs := List.append_nil xs

def W := Nat

class Small (α : Type) where

instance : Small Nat := ⟨⟩
instance [Small α] : Small (List α) := ⟨⟩

section
set_option allowUnsafeReducibility true
attribute [local reducible] W
example : Small (List W) := inferInstance
end

example : Small (List Nat) := inferInstance

def sumSq [Add α] [Mul α] (x y : α) : α := x * x + y * y
example : sumSq (3 : Int) 4 = 25 := by decide
