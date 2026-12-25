import Lean
/-! spec 002 FR36: a discrimination tree put together by hand, whose nodes aren't sorted. `getEntriesWithKeys` looks a key up in each node by
`Array.binSearch`; slean up to 1.14.0 went by steps of its own there, which end at another entry, or at none. -/
open Lean Meta DiscrTree

/-- the tree with the entry `k` under the keys `.star` and `ks[k]!`, in the order of `order` -/
def ks : Array Key := #[.star, .other, .arrow, .lit (.natVal 0)]
def tree (order : List Nat) : DiscrTree Nat :=
  { root := ({} : PersistentHashMap Key (Trie Nat)).insert .star (.node #[] (order.toArray.map fun k => (ks[k]!, .node #[k] #[]))) }
def found (order : List Nat) (k : Nat) : Nat := (getEntriesWithKeys (tree order) #[.star, ks[k]!]).size

/-- `getEntriesWithKeys`, compiled anew -/
elab "again_getEntriesWithKeys" : command => Elab.Command.liftCoreM do
  let some (.defnInfo v) := (← getEnv).find? ``Lean.Meta.DiscrTree.getEntriesWithKeys | throwError "no definition"
  addAndCompile (.defnDecl { v with name := `again })
again_getEntriesWithKeys
def foundAgain (order : List Nat) (k : Nat) : Nat := (again (tree order) #[.star, ks[k]!]).size
theorem same : found = foundAgain := rfl
theorem runs : found [0, 1, 0, 0] 1 ≠ foundAgain [0, 1, 0, 0] 1 := by native_decide
theorem boom : False := runs (congrFun (congrFun same _) _)
#print axioms boom
#eval (found [0, 1, 0, 0] 1, foundAgain [0, 1, 0, 0] 1)
