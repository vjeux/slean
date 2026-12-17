/-!
spec 023 FR54: grind's AC module asks `Sym.synthInstance?` whether an operator is associative,
commutative, idempotent or has an identity. That function catches type class resolution's internal
`isDefEqStuck` exception and answers `none`. The ported `getOpId?` once called
`Meta.synthInstance?`, which lets the exception through, so grind failed with
"internal exception: isDefEqStuck" (Mathlib's FreeAlgebra, Order.Floor.Defs, Schnirelmann, …).

The trigger: linarith's envelope `OfNatModule.Q N` for a `NatModule` that is not an `IntModule`.
Its `+` comes from grind's own classes, so a generic `Std.Associative` instance over another
class (here `MyAddSemigroup`, as Mathlib's `AddSemigroup` instance is) gets stuck on that
instance's argument while unifying the operator.
-/

structure N where
  x : Nat

instance : Lean.Grind.NatModule N where
  zero := ⟨0⟩
  add a b := ⟨a.x + b.x⟩
  nsmul := ⟨fun n a => ⟨n * a.x⟩⟩
  add_zero := sorry
  add_comm := sorry
  add_assoc := sorry
  zero_nsmul := sorry
  add_one_nsmul := sorry

instance : LE N := ⟨fun a b => a.x ≤ b.x⟩
instance : Std.IsPreorder N := sorry
instance : Lean.Grind.OrderedAdd N := sorry

class MyAddSemigroup (α : Type u) extends Add α where
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)

instance {α : Type u} [MyAddSemigroup α] : Std.Associative (α := α) (· + ·) :=
  ⟨MyAddSemigroup.add_assoc⟩

example (a b c : N) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by grind
example (a b c : N) (h : a + b ≤ c) : a + b ≤ c := by grind
example (a b c : N) (h : a + b ≤ c) (h' : c ≤ a) : a + b ≤ a := by grind
