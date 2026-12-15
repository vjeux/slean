import Lean
open Lean

/-! The module constants that a swapped module's initializer computes, given Rust values so the
module starts without its compiled original (spec 016 FR37), against Lean: PersistentHashMap's
shift/branching/maxDepth/maxCollisions, PersistentArray's initShift/branching/tooBig, SubExpr.Pos's
maxChildren/typeCoord/root and instances, Structural's maxCombinationSize, and structures that
use them (a hash map with colliding keys, an array past one node). -/

#eval (PersistentHashMap.shift, PersistentHashMap.branching, PersistentHashMap.maxDepth,
  PersistentHashMap.maxCollisions)
#eval (PersistentArray.initShift, PersistentArray.branching, PersistentArray.tooBig)
#eval (SubExpr.Pos.maxChildren, SubExpr.Pos.typeCoord, SubExpr.Pos.root,
  (default : SubExpr.Pos), (∅ : SubExpr.Pos))
#eval Elab.Structural.maxCombinationSize

structure K where
  n : Nat
  deriving BEq
instance : Hashable K := ⟨fun _ => 7⟩

#eval Id.run do
  let mut m : PersistentHashMap K Nat := {}
  for i in [0:20] do
    m := m.insert ⟨i⟩ (i * i)
  return (List.range 20).map fun i => m.find? ⟨i⟩

#eval Id.run do
  let mut a : PersistentArray Nat := {}
  for i in [0:100] do
    a := a.push i
  return (a.size, a[33]!, a[99]!, a.toList.foldl (· + ·) 0)
