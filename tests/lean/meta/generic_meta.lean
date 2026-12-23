import Lean
open Lean Meta Elab Term

/-! Meta.Basic's monad-generic combinators through their compiled generic entries: each is
fetched with `evalConst` (a closure over its boxed entry, so no call site specializes it) and
applied at TermElabM with the MonadControlT/Monad dictionaries, the erased arguments as `()`.
Covers withLocalDecl (binder info and kind), withLocalDeclD, withLetDecl, withLCtx, withLCtx',
withMCtx, withNewMCtxDepth, Meta.withIncRecDepth, MVarId.withContext, withLocalInstances,
withNewLocalInstance(s), and an exception through one. -/

/-- Apart from the application around it: up to v4.35.0 stock Lean's interpreter ends the process where it applies a
closure to more than 16 arguments at once. -/
@[noinline] def apart (x : α) : α := x

/-- Compiled code's own value of a constant: a closure over its boxed entry. -/
def getFn (α : Type) (name : Name) : TermElabM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

/-- The instance dictionaries, as the runtime objects compiled code passes. -/
def ctl : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM TermElabM)
def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad TermElabM)

abbrev T := TermElabM String
abbrev G (β : Type) := Unit → NonScalar → NonScalar → Unit → β

def ctxInfo : MetaM String := do
  let names ← (← getLCtx).getFVarIds.mapM fun f => return toString (← f.getUserName)
  return s!"lctx {names.toList}, local instances {(← getLocalInstances).size}"

#eval show TermElabM Unit from do
  let withLocalDecl' ← getFn (G (Name → BinderInfo → Expr → (Expr → T) → LocalDeclKind → T)) ``withLocalDecl
  let withLocalDeclD' ← getFn (G (Name → Expr → (Expr → T) → T)) ``withLocalDeclD
  let withLetDecl' ← getFn (G (Name → Expr → Expr → (Expr → T) → Bool → LocalDeclKind → T)) ``withLetDecl
  let withLCtx' ← getFn (G (LocalContext → LocalInstances → T → T)) ``withLCtx
  let withLCtxPrime ← getFn (G (LocalContext → T → T)) ``withLCtx'
  let withMCtx' ← getFn (G (MetavarContext → T → T)) ``withMCtx
  let withNewMCtxDepth' ← getFn (G (T → Bool → T)) ``withNewMCtxDepth
  let withIncRecDepth' ← getFn (G (T → T)) ``Meta.withIncRecDepth
  let withContext' ← getFn (G (MVarId → T → T)) ``MVarId.withContext
  let withLocalInstances' ← getFn (G (List LocalDecl → T → T)) ``withLocalInstances
  let withNewLocalInstance' ← getFn (G (Name → Expr → T → T)) ``withNewLocalInstance
  let withNewLocalInstances' ← getFn (G (Array Expr → Nat → T → T)) ``withNewLocalInstances
  let nat := Lean.mkConst ``Nat
  IO.println (← withLocalDecl' () ctl mon () `x .implicit nat (fun x => do
    let d ← x.fvarId!.getDecl
    return s!"{d.userName} : {← ppExpr d.type} implicit {d.binderInfo.isImplicit}; {← ctxInfo}") .default)
  IO.println (← withLocalDecl' () ctl mon () `w .default nat (fun w => do
    return s!"implementation detail {(← w.fvarId!.getDecl).isImplementationDetail}") .implDetail)
  IO.println (← withLocalDeclD' () ctl mon () `y (Lean.mkConst ``Bool) fun y => do
    return s!"{← y.fvarId!.getUserName} : {← ppExpr (← inferType y)}")
  IO.println (← apart (withLetDecl' () ctl mon () `z nat (mkNatLit 3) (fun z => do
    let d ← z.fvarId!.getDecl
    return s!"{d.userName} := {← ppExpr (d.value true)} nondep {d.isNondep}") true .default))
  IO.println (← withLocalDeclD' () ctl mon () `i (← mkAppM ``Inhabited #[nat]) fun _ => ctxInfo)
  IO.println (← withLocalDeclD' () ctl mon () `a nat fun _ =>
    withLocalDeclD' () ctl mon () `b nat fun _ => ctxInfo)
  let (lctx, insts) ← withLocalDeclD `c (← mkAppM ``Inhabited #[nat]) fun _ =>
    return ((← getLCtx), (← getLocalInstances))
  IO.println (← withLCtx' () ctl mon () lctx insts ctxInfo)
  IO.println (← withLCtxPrime () ctl mon () lctx ctxInfo)
  let m ← mkFreshExprMVar nat
  let saved ← getMCtx
  m.mvarId!.assign (mkNatLit 1)
  IO.println (← withMCtx' () ctl mon () saved do return s!"assigned inside: {← m.mvarId!.isAssigned}")
  IO.println s!"assigned after: {← m.mvarId!.isAssigned}"
  let lm ← mkFreshLevelMVar
  IO.println (← withNewMCtxDepth' () ctl mon () (do
    let m2 ← mkFreshExprMVar nat
    return s!"depth {(← getMCtx).depth}, outer {← m.mvarId!.isAssignable}, inner {← m2.mvarId!.isAssignable}, level {← isLevelMVarAssignable lm.mvarId!}") true)
  IO.println (← withNewMCtxDepth' () ctl mon () (do
    return s!"level without allowLevelAssignments {← isLevelMVarAssignable lm.mvarId!}") false)
  IO.println (← withIncRecDepth' () ctl mon () do return s!"rec depth {← MonadRecDepth.getRecDepth}")
  let g ← withLocalDeclD `d nat fun _ => return (← mkFreshExprMVar nat).mvarId!
  IO.println (← withContext' () ctl mon () g ctxInfo)
  withLocalDeclD `j (← mkAppM ``Inhabited #[Lean.mkConst ``Bool]) fun j => do
    let d ← j.fvarId!.getDecl
    IO.println (← withLCtx (← getLCtx) {} do withLocalInstances' () ctl mon () [d] ctxInfo)
    IO.println (← withLCtx (← getLCtx) {} do withNewLocalInstance' () ctl mon () ``Inhabited j ctxInfo)
    IO.println (← withLCtx (← getLCtx) {} do withNewLocalInstances' () ctl mon () #[j] 0 ctxInfo)
    IO.println (← withLCtx (← getLCtx) {} do withNewLocalInstances' () ctl mon () #[j] 1 ctxInfo)
  try discard <| withLocalDeclD' () ctl mon () `e nat fun _ => throwError "boom"
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
