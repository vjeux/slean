import Lean
open Lean

/-! PersistentHashSet.forIn and PersistentHashMap's ForIn instance against Lean: full loops,
early exits, an accumulating state, and the instance object fetched through `evalConst`. -/

def sumSet (s : PersistentHashSet Nat) : IO Nat := do
  let mut acc := 0
  for x in s do
    acc := acc + x
  return acc

def firstBig (s : PersistentHashSet Nat) : IO (Option Nat) := do
  for x in s do
    if x > 95 then return some x
  return none

def sumMap (m : PersistentHashMap Nat String) : IO (Nat × Nat) := do
  let mut keys := 0
  let mut chars := 0
  for (k, v) in m do
    keys := keys + k
    chars := chars + v.length
    if k == 1000 then break
  return (keys, chars)

unsafe def viaInst (m : PersistentHashMap Nat String) : CoreM Nat := do
  let f ← IO.ofExcept <| (← getEnv).evalConst (Unit → Unit → Unit → NonScalar → NonScalar → NonScalar → NonScalar) (← getOptions) ``PersistentHashMap.instForInProdOfMonad
  let inst : ForIn CoreM (PersistentHashMap Nat String) (Nat × String) :=
    unsafeCast (f () () () (unsafeCast (inferInstance : BEq Nat)) (unsafeCast (inferInstance : Hashable Nat)) (unsafeCast (inferInstance : Monad CoreM)))
  inst.forIn m 0 fun (k, _) acc => return .yield (acc + k)

#eval show CoreM Unit from do
  let s := (List.range 100).foldl (fun s i => s.insert i) ({} : PersistentHashSet Nat)
  IO.println s!"{← sumSet s} {← firstBig s |>.map Option.isSome} {← firstBig ({} : PersistentHashSet Nat)}"
  let m := (List.range 50).foldl (fun m i => m.insert i (toString i)) ({} : PersistentHashMap Nat String)
  IO.println s!"{← sumMap m} {← unsafe viaInst m}"
