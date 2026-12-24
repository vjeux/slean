import Lean
/-!
spec 027 FR67: what "Application type mismatch" says of types with metavariables, thrown by `mkAppM`, by `check` and by hand. The message
asks `Meta` about the two types when it's shown: whether they, and the types of these, are equal, which depends on what has a value and what
may get one at the depth where it was thrown, though that depth is over.
-/
open Lean Meta Elab Term
def said (what : String) (x : MetaM Expr) : MetaM Unit := do
  try logInfo m!"{what}: {← x}" catch e => logInfo m!"{what}: {e.toMessageData}"
run_meta do
  let v ← mkFreshLevelMVar
  let B ← mkFreshExprMVar (mkSort v)
  withLocalDeclD `α (mkSort 1) fun α => withLocalDeclD `β (mkSort 1) fun β => do
    let ty ← mkArrow α β
    withLocalDeclD `f ty fun f => withLocalDeclD `g ty fun g => do
      withLocalDeclD `hfg (← mkEq f g) fun hfg => do
        said "congr" <| mkAppM ``congr #[hfg, hfg]
        let u ← mkFreshLevelMVar
        let A ← mkFreshExprMVar (mkSort u)
        let a ← mkFreshExprMVar A
        said "lt" <| mkAppM ``LT.lt #[a, α]
        said "eq" <| mkAppM ``Eq #[a, α]
        said "eq, by hand" <| withNewMCtxDepth do throwAppTypeMismatch (mkApp2 (.const ``Eq [u]) A a) α
        said "check" <| do let e := mkApp3 (.const ``Eq [u]) A a α; check e; return e
        said "check at depth 1" <| withNewMCtxDepth do let e := mkApp3 (.const ``Eq [u]) A a α; check e; return e
        said "check of a made one" <| withNewMCtxDepth do
          let b ← mkFreshExprMVar B
          let e := mkApp3 (.const ``Eq [v]) B b α; check e; return e
