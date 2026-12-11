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

-- `instantiateLCtxMVars`: local, let and auxiliary declarations.
#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  withLocalDeclD `x (mkApp2 (mkConst ``Eq [1]) (mkConst ``Nat) m |>.app m) fun _ => do
  withLetDecl `y (mkConst ``Nat) m fun _ => do
  withAuxDecl `rec (mkConst ``Nat) `Foo.rec fun _ => do
    m.mvarId!.assign (mkNatLit 7)
    let lctx ← instantiateLCtxMVars (← getLCtx)
    for d in lctx do
      IO.println s!"{d.userName} : {d.type} := {d.value?} aux={d.isAuxDecl}"
    IO.println s!"{lctx.auxDeclToFullName.toList.map (·.2)}"

-- `instantiateMVarDeclMVars`: the goal's local context and type instantiated.
#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let g ← withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) m m) fun _ => do
    mkFreshExprMVar (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) m (mkNatLit 2))
  m.mvarId!.assign (mkNatLit 2)
  instantiateMVarDeclMVars g.mvarId!
  let d ← g.mvarId!.getDecl
  IO.println s!"type: {d.type}"
  for l in d.lctx do IO.println s!"{l.userName} : {l.type}"

-- `instantiateLocalDeclMVars`.
#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  withLocalDeclD `a (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) m m) fun a => do
  withLetDecl `b (mkConst ``Nat) m fun b => do
    m.mvarId!.assign (mkNatLit 4)
    let da ← instantiateLocalDeclMVars (← a.fvarId!.getDecl)
    let db ← instantiateLocalDeclMVars (← b.fvarId!.getDecl)
    IO.println s!"{da.userName} : {da.type}"
    IO.println s!"{db.userName} : {db.type} := {db.value}"

-- `hasAssignedLevelMVar`.
#eval show MetaM Unit from do
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let .mvar uid := u | throwError "not a level mvar"
  IO.println s!"{← hasAssignedLevelMVar (Level.max u v)} {← hasAssignedLevelMVar (Level.succ u)}"
  assignLevelMVar uid Level.zero
  IO.println s!"{← hasAssignedLevelMVar (Level.max v u)} {← hasAssignedLevelMVar (Level.imax u v)}"
  IO.println s!"{← hasAssignedLevelMVar (Level.succ u)} {← hasAssignedLevelMVar (Level.succ v)} {← hasAssignedLevelMVar Level.zero}"

-- `hasAssignedMVar`.
#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let e := mkApp2 (mkConst ``Nat.add) m n
  let l := mkLambda `x .default (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 0) n)
  let t := mkLet `y (mkConst ``Nat) m (.bvar 0)
  IO.println s!"{← hasAssignedMVar e} {← hasAssignedMVar l} {← hasAssignedMVar t}"
  m.mvarId!.assign (mkNatLit 1)
  IO.println s!"{← hasAssignedMVar e} {← hasAssignedMVar l} {← hasAssignedMVar t}"
  IO.println s!"{← hasAssignedMVar (mkMData {} m)} {← hasAssignedMVar (mkProj ``Prod 0 n)} {← hasAssignedMVar (mkConst ``Nat)}"

-- `instantiateExprMVars`.
#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  m.mvarId!.assign (mkNatLit 9)
  IO.println s!"{← instantiateExprMVars (mkApp2 (mkConst ``Nat.add) m m)}"

-- `instMonadMCtxStateMMetavarContext` and `instMonadMCtxStateRefT'MetavarContextST`.
#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let act : StateM MetavarContext (Bool × Bool) := do
    let before ← m.mvarId!.isAssigned
    m.mvarId!.assign (mkNatLit 5)
    return (before, ← m.mvarId!.isAssigned)
  let (r, mctx) := act.run (← getMCtx)
  IO.println s!"StateM: {r} {(mctx.getExprAssignmentCore? m.mvarId!).isSome}"
  let act2 : StateRefT MetavarContext (ST IO.RealWorld) Bool := do
    m.mvarId!.assign (mkNatLit 6)
    m.mvarId!.isAssigned
  let r2 ← (act2.run' (← getMCtx) : BaseIO Bool)
  IO.println s!"StateRefT: {r2}"
