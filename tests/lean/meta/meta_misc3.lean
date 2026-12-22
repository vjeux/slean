import Lean
open Lean Meta

/-! testHelper, matchHelper?, getGoalPrefix, DiagSummary.isEmpty and registerGetEqnsFn against
Lean: the predicate retried after whnf, a conv goal's prefix, an empty summary, and the
registration refused after initialization. -/

def MyEq := @Eq Nat 1 1

#eval show MetaM Unit from do
  let e := mkConst ``MyEq
  IO.println s!"{← testHelper e fun e => return e.isAppOf ``Eq}"
  IO.println s!"{(← matchHelper? e fun e => return e.eq?).isSome}"
  IO.println s!"{(← matchEq? e).isSome}"
  let g ← mkFreshExprMVar (mkConst ``Nat)
  IO.println s!"{getGoalPrefix (← g.mvarId!.getDecl)}"
  let lhs ← mkFreshExprMVar (mkConst ``Nat)
  let conv ← mkFreshExprMVar (mkLHSGoalRaw (← mkEq lhs lhs))
  IO.println s!"{getGoalPrefix (← conv.mvarId!.getDecl)}"
  IO.println s!"{({} : DiagSummary).isEmpty}"
  let r ← (registerGetEqnsFn (fun _ => return none)).toBaseIO
  match r with
  | .ok _ => IO.println "registered"
  | .error e => IO.println s!"error: {e}"
