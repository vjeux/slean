import Lean
/-!
`deriving Inhabited` of a structure whose default value shares its parts: 2^60 of them as a tree and 60 as a graph. Which
instances the value uses is looked for once in each (spec 023 FR53).
-/
open Lean Elab Term

/-- `n` layers over a term, each the one below twice. -/
elab "layers " n:num e:term : term => do
  let e ← elabTermEnsuringType e (mkConst ``Nat)
  return (List.range n.getNat).foldl (fun e _ => mkApp2 (mkConst ``Nat.add) e e) e

structure Few (α : Type) [Inhabited α] (k : Nat) where
  a : α
  n : Nat := layers 3 k
deriving Inhabited
#eval (default : Few Nat 5).n

structure Many (α β : Type) [Inhabited α] [Inhabited β] (k : Nat) where
  a : α
  n : Nat := layers 60 k
deriving Inhabited
#check @instInhabitedMany
