import Lean

structure Box (α : Type u) where
  val : α

open Lean Meta in
#eval show MetaM Unit from do
  let v ← mkFreshLevelMVar
  withLocalDeclD `α (mkSort (.succ v)) fun α => do
    let u ← mkFreshLevelMVar
    let n ← mkFreshExprMVar (mkSort (.succ u))
    let m ← mkFreshExprMVar (mkSort (.succ u))
    let b := mkApp (.const ``Box [u]) n
    let r1 ← isDefEq m b
    let r2 ← isDefEq n α
    let r3 ← isDefEq m b
    IO.println (r1, r2, r3)
