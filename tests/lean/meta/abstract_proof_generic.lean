import Lean
open Lean Meta

/-! abstractProof through its compiled generic entry (fetched with `evalConst`, applied at MetaM
with the Monad/MonadLiftT/MonadEnv/MonadOptions/MonadFinally dictionaries): the proof becomes an
auxiliary theorem applied to its free variables, its type beta/zeta-reduced and post-processed,
and the cache reused for an identical proof (and not for one with sorry). -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
def liftI : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM MetaM)
def envI : NonScalar := unsafe unsafeCast (inferInstance : MonadEnv MetaM)
def optI : NonScalar := unsafe unsafeCast (inferInstance : MonadOptions MetaM)
def finI : NonScalar := unsafe unsafeCast (inferInstance : MonadFinally MetaM)

#eval show MetaM Unit from do
  let abs ← getFn (Unit → NonScalar → NonScalar → NonScalar → NonScalar → NonScalar → Expr → Bool → (Expr → MetaM Expr) → MetaM Expr) ``abstractProof
  let p ← mkEqRefl (mkNatLit 2)
  let r1 ← abs () mon liftI envI optI finI p true pure
  IO.println s!"{r1.isConst} {← ppExpr (← inferType r1)}"
  let r2 ← abs () mon liftI envI optI finI p true pure
  IO.println s!"cached: {r1 == r2}"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let beta := mkApp (mkLambda `x .default (mkConst ``Nat) (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) (mkBVar 0) (mkBVar 0))) n
    let q ← mkExpectedTypeHint (← mkEqRefl n) beta
    let r3 ← abs () mon liftI envI optI finI q true (fun t => do IO.println s!"post: {← ppExpr t}"; pure t)
    IO.println s!"{r3.getAppNumArgs} {← ppExpr (← inferType r3)}"
