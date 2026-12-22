import Lean
open Lean Meta Sym

/-!
spec 003 FR27: `SymM`'s state as a program sees it: the terms it shared and its caches, in Lean's own maps;
and a state that a program makes. The output is reference Lean's.
-/

#eval show MetaM _ from SymM.run do
  let a ← shareCommon (mkNatLit 3)
  let s ← get
  return (s.share.set.toList.length, s.inferType.toList.length, (s.share.set.find? { expr := a }).isSome)

run_meta do
  match shareCommonAlpha (mkNatLit 3) {} { env := ← getEnv } {} with
  | .ok r s => logInfo m!"{r} {s.set.toList.length}"
  | .error _ _ => logInfo "error"

-- the caches, filled and read
#eval show MetaM _ from SymM.run do
  let n ← shareCommon (mkNatLit 3)
  let e ← shareCommon (mkApp (mkConst ``Nat.succ) n)
  let t ← Sym.inferType e
  let u ← Sym.getLevel t
  let b ← Sym.isDefEqI e n
  let c ← canon e
  let s ← get
  return (s.inferType.toList.length, s.getLevel.toList.length, s.defEqI.toList.length,
    s.canon.cache.size, s.canon.cacheInType.size, u, b, isSameExpr c e, s.inferType.toList.map (·.2))

-- a state a program makes: what it shared stays shared, its cached types are taken
#eval show MetaM _ from SymM.run do
  let two := mkNatLit 2
  modify fun s => { s with
    share.set := s.share.set.insert { expr := two }
    inferType := s.inferType.insert { expr := two } (mkConst ``Int) }
  let r ← shareCommon (mkNatLit 2)
  let t ← Sym.inferType two
  return (isSameExpr r two, t)

-- one state in two monads
#eval show MetaM _ from SymM.run do
  let e ← shareCommon (mkApp (mkConst ``Nat.succ) (mkNatLit 5))
  let s ← get
  let f ← shareCommon (mkApp (mkConst ``Nat.succ) (mkNatLit 6))
  let after := (← get).share.set.toList.length
  set s
  let before := (← get).share.set.toList.length
  let f' ← shareCommon (mkApp (mkConst ``Nat.succ) (mkNatLit 6))
  return (before, after, isSameExpr f f', isSameExpr e (← shareCommon (mkApp (mkConst ``Nat.succ) (mkNatLit 5))))

-- a check that fails leaves what was noted
abbrev ab := 7
run_meta do
  let e := mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``Nat.succ) (mkNatLit 1)) (mkApp (mkConst ``Nat.succ) (mkConst ``ab))
  match shareCommonAlpha e {} { env := ← getEnv, checkReducible := true } {} with
  | .ok r s => logInfo m!"{r} {s.set.toList.length}"
  | .error c s => logInfo m!"error {(c.toList.map fun (k, v) => s!"{k.expr} {v}").toArray.qsort (· < ·)} {s.set.toList.length}"

-- after some work
def work : SymM Expr := do
  let e ← shareCommon (mkNatAdd (mkNatLit 1) (mkNatLit 2))
  let _ ← Sym.inferType e
  let _ ← Sym.getLevel (mkConst ``Nat)
  return e
run_meta SymM.run do
  let _ ← work
  IO.println s!"inferType: {((← get).inferType.foldl (fun n _ _ => n + 1) 0 : Nat)}"
run_meta SymM.run do
  let _ ← work
  IO.println s!"share.set: {((← get).share.set.fold (fun n _ => n + 1) 0 : Nat)}"
run_meta SymM.run do
  let e ← work
  let s ← get
  IO.println s!"found: {s.share.set.contains { expr := e }} {(s.inferType.find? { expr := e }).isSome}"
