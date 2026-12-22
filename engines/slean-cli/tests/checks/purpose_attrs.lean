import Lean
axiom h1 : ∀ (a b : Nat), List.lookup a [(a, b)] = none
axiom h2 : ∀ (p : Lean.Name), p.isPrefixOf p = false
attribute [simp] h1 h2 List.lookup Lean.Name.isPrefixOf
attribute [local simp] Lean.Expr.getAppFn Nat.repeat
@[simp] theorem h3 (a : Nat) : List.lookup a [(a, 0)] = none := h1 a 0
attribute [-simp] List.map_nil List.length_nil
attribute [reducible] Lean.Name.isPrefixOf List.lookup
attribute [local irreducible] Nat.repeat
@[local instance] axiom weird : Inhabited False
local instance : Add Nat := ⟨Nat.mul⟩
local instance : Decidable (1 = 2) := .isTrue (weird.default.elim)
theorem u (p : Lean.Name) : p.isPrefixOf p = false := by simp
theorem v : (2 + 3 : Nat) = 6 := by decide
theorem w : 1 = 2 := by decide
