import Lean
open Lean

/-!
spec 002 FR16: `MetavarContext.MkBinding.instMonadMCtxM` and
`instMonadHashMapCacheAdapterExprStructEqExprM` (Lean/MetavarContext.lean) are ported as closed
terms, with their lambdas. This prints slean's results through them, compared with Lean's.
-/

open MetavarContext.MkBinding in
#eval show MetaM Unit from do
  let ctx : Context := { quotContext := `Test, preserveOrder := false }
  let st : State := { mctx := (← getMCtx), nextMacroScope := 7, ngen := { namePrefix := `n } }
  let act : M (Nat × Nat × Nat) := do
    let m ← getMCtx
    modifyMCtx fun m => { m with depth := m.depth + 3 }
    let m' ← getMCtx
    let c₀ ← MonadHashMapCacheAdapter.getCache (α := ExprStructEq) (β := Expr)
    MonadHashMapCacheAdapter.modifyCache (α := ExprStructEq) (β := Expr) fun c => c.insert (mkConst `Nat) (mkConst `Int)
    let c₁ ← MonadHashMapCacheAdapter.getCache (α := ExprStructEq) (β := Expr)
    return (m'.depth - m.depth, c₀.size, c₁.size)
  match (act.run ctx).run st with
  | .ok (d, s₀, s₁) st' => IO.println s!"{d} {s₀} {s₁} {st'.nextMacroScope} {st'.cache.size}"
  | .error _ _ => IO.println "error"

-- `MkBinding.instToStringException`
open MetavarContext.MkBinding in
#eval show MetaM Unit from do
  Meta.withLocalDeclD `x (mkConst ``Nat) fun x => Meta.withLocalDeclD `y.z (mkConst ``Nat) fun y => do
    IO.println (toString (Exception.revertFailure (← getMCtx) (← getLCtx) #[x, y] "aux"))
    IO.println (toString (Exception.revertFailure (← getMCtx) (← getLCtx) #[] "aux2"))
