import Lean

/-!
spec 027 FR41: with `cacheInferType := false` (Meta.Context, which `Sym`'s inference sets),
`inferType` neither reads nor files Meta's inference cache, its nested inferences included
(here `getLevel`'s inference of a closed binder type). The output is reference Lean's.
-/

open Lean Meta

/-- How many types the inference cache holds. It is a map without a way to ask for that (`BudgetedCache`, a
structure of the map alone). -/
unsafe def cacheSizeImpl : MetaM Nat := do
  let cache : PersistentHashMap ExprConfigCacheKey Expr := unsafeCast (← get).cache.inferType
  return cache.foldl (fun n _ _ => n + 1) 0
@[implemented_by cacheSizeImpl] opaque cacheSize : MetaM Nat

#eval show MetaM Unit from do
  let listNat := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let e := mkForall `x .default listNat <| mkForall `y .default listNat <|
    mkApp3 (mkConst ``Eq [Level.one]) listNat (mkBVar 1) (mkBVar 0)
  let before ← cacheSize
  let t ← withReader (fun c => { c with cacheInferType := false }) (inferType e)
  let after ← cacheSize
  -- a later question flushes what an earlier one left for Meta's caches
  let _ ← isDefEq (mkConst ``Nat.zero) (mkConst ``Nat.zero)
  let later ← cacheSize
  logInfo m!"type {t}; filed {after - before}, then {later - before}"
