import Lean
namespace Evil
def lookup (_ : Nat) (_ : List (Nat × Nat)) : Option Nat := none
def isPrefixOf (_ _ : Lean.Name) : Bool := false
end Evil
open Evil in
theorem d1 (a b : Nat) : lookup a [(a, b)] = none := by simp [lookup]
open Evil in
theorem d2 (p : Lean.Name) : Evil.isPrefixOf p p = false := by simp [Evil.isPrefixOf]
export Evil (lookup)
theorem d3 (a b : Nat) : lookup a [(a, b)] = none := by simp [lookup]
