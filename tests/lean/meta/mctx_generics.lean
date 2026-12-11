import Lean
open Lean Meta

/-!
spec 004 FR3: Lean/MetavarContext.lean's monad-generic accessors and updates (`setMCtx`,
`getLevelMVarAssignment?`, `isLevelMVarAssigned`, `assignLevelMVar`, `MVarId.assign`,
`MVarId.isDelayedAssigned`, `MVarId.isAssignedOrDelayedAssigned`, `MVarId.isInstanceTyped`,
`MVarId.markInstanceTyped`, `MetavarContext.findLevelDecl?`) are ported, as the compiled code
builds them. Called here at `MetaM`'s instances, they print slean's results.
-/

#eval show MetaM Unit from do
  let u ← mkFreshLevelMVar
  let .mvar l := u | throwError "not a level mvar"
  IO.println s!"assigned: {← isLevelMVarAssigned l}, {(← getLevelMVarAssignment? l).isSome}"
  assignLevelMVar l Level.one
  IO.println s!"assigned: {← isLevelMVarAssigned l}, {(← getLevelMVarAssignment? l)}"
  IO.println s!"decl: {((← getMCtx).findLevelDecl? l).isSome}"
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let id := m.mvarId!
  IO.println s!"{← id.isAssigned} {← id.isDelayedAssigned} {← id.isAssignedOrDelayedAssigned}"
  IO.println s!"instance typed: {← id.isInstanceTyped}"
  id.markInstanceTyped
  IO.println s!"instance typed: {← id.isInstanceTyped}"
  let saved ← getMCtx
  id.assign (mkNatLit 3)
  IO.println s!"{← id.isAssigned} {← id.isAssignedOrDelayedAssigned} {← instantiateMVars m}"
  setMCtx saved
  IO.println s!"restored: {← id.isAssigned}"

#eval show MetaM Unit from do
  let u ← mkFreshLevelMVar
  let .mvar l := u | throwError "not a level mvar"
  IO.println s!"level assignable: {← isLevelMVarAssignable l}"
  let m ← mkFreshExprMVar (mkConst ``Nat) (userName := `n)
  let id := m.mvarId!
  IO.println s!"assignable: {← id.isAssignable}"
  id.modifyDecl fun d => { d with userName := `renamed }
  IO.println s!"user name: {(← id.getDecl).userName}"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let g ← mkFreshExprMVar (mkConst ``Nat)
    let gid := g.mvarId!
    gid.setFVarBinderInfo x.fvarId! .implicit
    gid.setFVarType x.fvarId! (mkConst ``Int)
    gid.setFVarKind x.fvarId! .implDetail
    let d := (← gid.getDecl).lctx.get! x.fvarId!
    IO.println s!"local: {d.binderInfo == .implicit} {d.type} {d.kind == .implDetail}"
    gid.modifyLCtx fun lctx => lctx.setUserName x.fvarId! `y
    IO.println s!"renamed local: {((← gid.getDecl).lctx.get! x.fvarId!).userName}"
    let p ← mkFreshExprMVar (mkConst ``Nat)
    assignDelayedMVar gid #[x] p.mvarId!
    IO.println s!"delayed: {← gid.isDelayedAssigned} {← gid.isAssignedOrDelayedAssigned}"

#eval show MetaM Unit from do
  let u ← mkFreshLevelMVar
  let .mvar l := u | throwError "not a level mvar"
  assignLevelMVar l (Level.succ Level.zero)
  IO.println s!"level: {← instantiateLevelMVars (Level.max u Level.zero)}"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let a ← mkFreshExprMVar (mkConst ``Nat)
    let b ← mkFreshExprMVar (mkConst ``Nat)
    let c ← mkFreshExprMVar (mkConst ``Nat)
    assignDelayedMVar a.mvarId! #[x] b.mvarId!
    assignDelayedMVar b.mvarId! #[x] c.mvarId!
    IO.println s!"root is c: {(← getDelayedMVarRoot a.mvarId!) == c.mvarId!}"
    IO.println s!"root of c: {(← getDelayedMVarRoot c.mvarId!) == c.mvarId!}"

-- `instMonadMCtxOfMonadLift`: the instance at `ReaderT Nat MetaM`.
#eval show MetaM Unit from do
  let act : ReaderT Nat MetaM Bool := do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    m.mvarId!.assign (mkNatLit 1)
    let mctx ← getMCtx
    setMCtx mctx
    m.mvarId!.isAssigned
  IO.println s!"lifted: {← act.run 0}"
