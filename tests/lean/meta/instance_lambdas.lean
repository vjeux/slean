import Lean
open Lean Meta

/-! The lambdas behind FR46's generated instance constants, against Lean: Level's ToFormat,
ToString and Quote instances, Repr of Level.Data, AbstractMVars' MonadMCtx (abstractMVars over
an expression with metavariables), MkTableKey's MonadMCtx (instance problems with metavariables,
cached by their table key), and BEq InstanceEntry (re-adding an instance). -/

#eval show MetaM Unit from do
  let u := mkLevelMax (mkLevelSucc (mkLevelParam `u)) (mkLevelIMax (mkLevelParam `v) Level.one)
  IO.println (format u)
  IO.println (toString u)
  IO.println (toString (Level.zero, Level.one))
  IO.println (repr u.data)
  IO.println (repr Level.zero.data)
  IO.println (reprPrec u.data 1024)

#eval show MetaM Unit from do
  let u := mkLevelSucc (mkLevelParam `w)
  let stx ← `(term| Type $(quote u))
  IO.println stx

#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let n ← mkFreshLevelMVar
  let e := mkApp2 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) m
  let r ← abstractMVars (mkApp e (mkSort (mkLevelSucc n)))
  IO.println s!"{r.numMVars} {r.paramNames} {← ppExpr r.expr}"

#eval show MetaM Unit from do
  let α ← mkFreshExprMVar (mkSort Level.one)
  let inst ← synthInstance? (mkApp (mkConst ``Inhabited [Level.one]) (mkConst ``Nat))
  IO.println s!"{inst.isSome}"
  let inst2 ← synthInstance? (mkApp2 (mkConst ``HAdd [Level.zero, Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat) |>.app α)
  IO.println s!"{inst2.isSome} {← ppExpr (← instantiateMVars α)}"
