import Lean
class Shape (α : Type) where
  name : String
def shapeName (α : Type) [s : Shape α] : String := s.name
instance : Shape Bool := ⟨"Bool"⟩
instance (priority := low) shapeNatLow : Shape Nat := ⟨"Nat/low"⟩
section
local instance shapeNatA : Shape Nat := ⟨"Nat/A"⟩
local instance shapeNatB : Shape Nat := ⟨"Nat/B"⟩
instance {α β : Type} [Shape α] [Shape β] : Shape (α × β) := ⟨s!"({shapeName α} × {shapeName β})"⟩
instance {α : Type} [Shape α] : Shape (List α) := ⟨s!"List {shapeName α}"⟩
#synth Shape Nat
#eval shapeName (List (Nat × Bool))
end
section
local instance shapeNatB2 : Shape Nat := ⟨"Nat/B"⟩
local instance shapeNatA2 : Shape Nat := ⟨"Nat/A"⟩
#synth Shape Nat
#eval shapeName (List (Nat × Bool))
end
#discr_tree_simp_key Nat.add_zero
#discr_tree_simp_key List.length_append
