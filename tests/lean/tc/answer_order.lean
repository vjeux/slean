import Lean
/-!
spec 023 FR34, FR35: type class resolution tries instances in Lean's order (priority, then the
most recently declared first, local instances before global ones), answers the same queries with
the same instances, and traces the search node for node: goals, the instance list, `apply`,
`tryResolve`, answers, resumption, the cache, and the result.
-/

class Shape (α : Type) where name : String

instance (priority := low) lowShape : Shape Nat := ⟨"low"⟩
instance firstShape : Shape Nat := ⟨"first"⟩
instance secondShape : Shape Nat := ⟨"second"⟩
instance (priority := high) highShape : Shape Bool := ⟨"high"⟩
instance plainBool : Shape Bool := ⟨"plain"⟩

instance [Shape α] [Shape β] : Shape (α × β) := ⟨"pair"⟩
instance [Shape α] : Shape (List α) := ⟨"list"⟩

#eval (Shape.name (α := Nat))
#eval (Shape.name (α := Bool))

set_option trace.Meta.synthInstance true in
#synth Shape (List (Nat × Bool))

-- A local instance comes first.
set_option trace.Meta.synthInstance true in
example (α : Type) [s : Shape α] : Shape (α × Nat) := inferInstance

-- Out-parameters: the query is normalized, the answer assigns them.
class Conv (α : Type) (β : outParam Type) where conv : α → β
instance : Conv Nat Int := ⟨Int.ofNat⟩
instance [Conv α β] : Conv (List α) (List β) := ⟨List.map Conv.conv⟩

set_option trace.Meta.synthInstance true in
#check (Conv.conv [1, 2] : List Int)

-- Failure and its trace (`trySynthInstance` answers `none`).
open Lean Meta in
set_option trace.Meta.synthInstance true in
#eval show MetaM Unit from do
  let r ← trySynthInstance (mkApp (mkConst ``Shape) (mkConst ``String))
  IO.println (repr (r matches .none))

-- The cache: a repeated query is served from it, a traced one is searched once more.
set_option trace.Meta.synthInstance.cache true in
example : Shape (Nat × Nat) := inferInstance
set_option trace.Meta.synthInstance.cache true in
example : Shape (Nat × Nat) := inferInstance
