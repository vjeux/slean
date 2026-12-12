import Lean
open Lean

/-!
spec 002 FR16: `MetavarContext.LevelMVarToParam.instMonadMCtxM` and
`instMonadCacheExprStructEqExprM` (Lean/MetavarContext.lean) are ported as closed terms, with
their lambdas. This prints slean's results through them, compared with Lean's.
-/

open MetavarContext.LevelMVarToParam in
#eval show MetaM Unit from do
  let ctx : Context := { paramNamePrefix := `u, alreadyUsedPred := fun _ => false, except := fun _ => false }
  let st : State := { mctx := (← getMCtx), paramNames := #[`v], nextParamIdx := 3 }
  let act : M (Nat × Bool × Option Expr × Option Expr) := do
    let m ← getMCtx
    modifyMCtx fun m => { m with depth := m.depth + 2 }
    let m' ← getMCtx
    let k : ExprStructEq := mkConst `Nat
    let before ← MonadCache.findCached? k
    MonadCache.cache k (mkConst `Int)
    let after ← MonadCache.findCached? k
    return (m'.depth - m.depth, m.depth == st.mctx.depth, before, after)
  let ((d, same, b, a), st') := (act.run ctx).run st
  IO.println s!"{d} {same} {b} {a} {st'.paramNames} {st'.nextParamIdx} {st'.mctx.depth}"
