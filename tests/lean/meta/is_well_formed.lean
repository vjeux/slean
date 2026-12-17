import Lean
open Lean Meta

/-!
spec 004 FR3: `MetavarContext.isWellFormed` (over the caller's `Monad`/`MonadMCtx`, as the
compiled code builds it) is ported with its lambdas. This prints slean's results, compared with
Lean's.
-/

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let outer ← getLCtx
  withLocalDeclD `x nat fun x => do
    let inner ← getLCtx
    let m ← mkFreshExprMVar nat           -- declared in `inner`
    let m2 ← mkFreshExprMVar nat           -- assigned below
    m2.mvarId!.assign x
    let tests : List (String × LocalContext × Expr) := [
      ("const", outer, nat),
      ("fvar in", inner, x),
      ("fvar out", outer, x),
      ("app out", outer, mkApp (mkConst ``Nat.succ) x),
      ("app in", inner, mkApp (mkConst ``Nat.succ) x),
      ("lam", outer, .lam `y nat (.bvar 0) .default),
      ("lam fvar", outer, .lam `y nat x .default),
      ("forall", inner, .forallE `y nat x .default),
      ("let", outer, .letE `y nat (mkNatLit 1) (.bvar 0) false),
      ("let fvar", outer, .letE `y nat x (.bvar 0) false),
      ("let body", inner, .letE `y nat (mkNatLit 1) x false),
      ("mdata", outer, .mdata {} x),
      ("proj", inner, .proj ``Prod 0 x),
      ("mvar in", inner, m),
      ("mvar out", outer, m),
      ("assigned out", outer, m2),
      ("assigned in", inner, m2)]
    for (n, lctx, e) in tests do
      IO.println s!"{n}: {← MetavarContext.isWellFormed lctx e}"
