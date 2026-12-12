import Lean

/-!
spec 001 FR1/FR3, spec 004 FR9: instance declarations go through `computeSynthOrder`,
`mkInstanceKey` and `checkNonClassInstance` (Lean.Meta.Instances, ported in
crates/slean-meta/src/instances.rs): the synthesis order of instance-implicit arguments (traced by
`trace.Meta.synthOrder`), out-params and semi-out-params, the two `checkSynthOrder` errors and the
error for an instance whose type is not a class, and instances that resolve afterwards.
-/

class Foo (α : Type) where foo : α
class Bar (α : Type) (β : outParam Type) where bar : α → β
class Baz (α : Type) (β : semiOutParam Type) where baz : α → β

set_option trace.Meta.synthOrder true in
instance instFooProd {α β : Type} [Foo α] [Foo β] : Foo (α × β) := ⟨(Foo.foo, Foo.foo)⟩

set_option trace.Meta.synthOrder true in
instance instBarList {α β : Type} [Bar α β] : Bar (List α) (List β) := ⟨fun l => l.map Bar.bar⟩

set_option trace.Meta.synthOrder true in
instance instFooOfBar {α β : Type} [Bar α β] [Foo α] : Foo (Option β) := ⟨some (Bar.bar (Foo.foo : α))⟩

set_option trace.Meta.synthOrder true in
instance instBazNat : Baz Nat Int := ⟨Int.ofNat⟩

-- No order: every remaining argument mentions a metavariable.
instance instBad {α β : Type} [Foo β] : Foo α := ⟨sorry⟩

-- An out-param left as a metavariable.
instance instBad2 {α β : Type} [Foo α] : Bar α β := ⟨sorry⟩

-- Not a class.
instance instNotClass : Nat := 3

set_option synthInstance.checkSynthOrder false in
instance instUnchecked {α β : Type} [Foo β] : Foo α := ⟨sorry⟩

instance : Foo Nat := ⟨0⟩
instance : Bar Nat Bool := ⟨fun n => n == 0⟩
#eval (Foo.foo : Nat × Nat)
#eval Bar.bar [1, 0, 2]
