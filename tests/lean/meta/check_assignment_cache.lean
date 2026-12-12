import Lean
open Lean Meta

/-! `CheckAssignmentM`'s `MonadCache Expr Expr` instance (ExprDefEq.lean:991-998: findCached? and
cache over the state's map), against Lean: assignments that go through checkAssignment with
shared subterms (cached), with an mvar of a smaller local context (pruned through the cache),
and a failing occurs check. -/

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
    let m ← mkFreshExprMVar nat
    let t ← mkAppM ``HAdd.hAdd #[x, x]
    let big ← mkAppM ``HAdd.hAdd #[t, t]
    IO.println (← isDefEq m (← mkAppM ``HMul.hMul #[big, big]))
    IO.println (← ppExpr (← instantiateMVars m))
    -- an mvar created before `z`: assigning a term with `z` must fail
    let m2 ← mkFreshExprMVar nat
    let r ← withLocalDeclD `z nat fun z => do
      let s ← mkAppM ``HAdd.hAdd #[z, y]
      isDefEq m2 (← mkAppM ``HAdd.hAdd #[s, s])
    IO.println r
    -- occurs check
    let m3 ← mkFreshExprMVar nat
    IO.println (← isDefEq m3 (← mkAppM ``Nat.succ #[m3]))
    -- an mvar applied to fvars (Miller pattern) with repeated subterms
    let fty ← mkArrow nat nat
    let f ← mkFreshExprMVar fty
    let rhs ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[x, y], ← mkAppM ``HAdd.hAdd #[x, y]]
    IO.println (← isDefEq (mkApp f x) rhs)
    IO.println (← ppExpr (← instantiateMVars f))
