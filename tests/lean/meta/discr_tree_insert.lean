import Lean
open Lean Meta

/-! DiscrTree insertion against Lean through the unspecialized insertKeyValue: shared prefixes
(chains splitting into nodes), keys inserted before and after existing children (binInsertM's
cases), a duplicate value replaced by insertVal, and values at an inner node. The tree is printed
with its ToFormat instance. -/

@[nospecialize] def ins [BEq α] (d : DiscrTree α) (ks : Array DiscrTree.Key) (v : α) : DiscrTree α :=
  d.insertKeyValue ks v

def k (n : Name) (a : Nat := 0) : DiscrTree.Key := .const n a

#eval show MetaM Unit from do
  let mut d : DiscrTree Nat := DiscrTree.empty
  d := ins d #[k `f 2, k `a, k `b] 1
  IO.println (format d)
  d := ins d #[k `f 2, k `a, k `c] 2
  IO.println (format d)
  d := ins d #[k `f 2, k `a, k `a] 3
  d := ins d #[k `f 2, k `a, k `d] 4
  d := ins d #[k `f 2, .star, k `b] 5
  d := ins d #[k `f 2, k `a, k `b] 1
  d := ins d #[k `f 2, k `a, k `b] 6
  IO.println (format d)
  d := ins d #[k `g, .lit (.natVal 3)] 7
  d := ins d #[k `g, .lit (.natVal 1)] 8
  d := ins d #[k `g, .lit (.natVal 2)] 9
  d := ins d #[k `g] 10
  IO.println (format d)
