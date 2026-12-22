import Lean
open Lean Meta Elab Term

/-! The rest of Meta.Basic's monad-generic combinators through their compiled generic entries
(fetched with `evalConst`, applied at TermElabM with the dictionaries): withAuxDecl,
withExistingLocalDecls, withNewBinderInfos, withImplicitBinderInfos, withPrimedNames,
withTrackingZetaDeltaSet, withZetaDeltaSet, withoutModifyingMCtx, withErasedFVars,
withLocalDecls(D, DND), MVarId.freshenLCtxUserNamesSinceIdx, and the MetaM-level
withReplaceFVarId and isDefEqNoConstantApprox. -/

def getFn (α : Type) (name : Name) : TermElabM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def ctl : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM TermElabM)
def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad TermElabM)
def lift : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM TermElabM)
def lctxI : NonScalar := unsafe unsafeCast (inferInstance : MonadLCtx TermElabM)
def mctxI : NonScalar := unsafe unsafeCast (inferInstance : MonadMCtx TermElabM)
def inhS : NonScalar := unsafe unsafeCast (inferInstance : Inhabited String)

abbrev T := TermElabM String
abbrev G (β : Type) := Unit → NonScalar → NonScalar → Unit → β

def ctxInfo : MetaM String := do
  let decls ← (← getLCtx).getFVarIds.mapM fun f => do
    let d ← f.getDecl
    return s!"{d.userName.eraseMacroScopes}{if d.userName.hasMacroScopes then "†" else ""}:{repr d.binderInfo}{if d.isAuxDecl then "(aux)" else ""}"
  return s!"{decls.toList} insts {(← getLocalInstances).size}"

#eval show TermElabM Unit from do
  let nat := Lean.mkConst ``Nat
  let withAuxDecl' ← getFn (G (Name → Expr → Name → (Expr → T) → T)) ``withAuxDecl
  IO.println (← withAuxDecl' () ctl mon () `f nat `Foo.f fun _ => ctxInfo)
  let inhNat ← mkAppM ``Inhabited #[nat]
  let (decls, fvs) ← withLocalDeclD `a nat fun a => withLocalDeclD `b inhNat fun b => do
    return ([← a.fvarId!.getDecl, ← b.fvarId!.getDecl], #[a, b])
  let withExisting' ← getFn (G (List LocalDecl → T → T)) ``withExistingLocalDecls
  IO.println (← withExisting' () ctl mon () decls ctxInfo)
  withExistingLocalDecls decls do
    let withNewBinderInfos' ← getFn (G (Array (FVarId × BinderInfo) → T → T)) ``withNewBinderInfos
    IO.println (← withNewBinderInfos' () ctl mon () #[(fvs[0]!.fvarId!, .strictImplicit)] ctxInfo)
    let withImplicit' ← getFn (G (Array Expr → T → T)) ``withImplicitBinderInfos
    IO.println (← withImplicit' () ctl mon () fvs ctxInfo)
    let withPrimed' ← getFn (G (Array Expr → T → T)) ``withPrimedNames
    IO.println (← withPrimed' () ctl mon () #[fvs[1]!] ctxInfo)
    let withErased' ← getFn (Unit → NonScalar → NonScalar → Unit → NonScalar → NonScalar → Array FVarId → T → T) ``withErasedFVars
    IO.println (← withErased' () ctl mon () lctxI lift #[fvs[1]!.fvarId!] ctxInfo)
    let freshen' ← getFn (Unit → NonScalar → NonScalar → NonScalar → MVarId → Nat → TermElabM Unit) ``MVarId.freshenLCtxUserNamesSinceIdx
    let g ← mkFreshExprMVar nat
    freshen' () mon mctxI lift g.mvarId! 1
    IO.println (← g.mvarId!.withContext ctxInfo)
    try freshen' () mon mctxI lift ⟨`nope⟩ 0 catch e => IO.println s!"{← e.toMessageData.toString}"
  let withTZS' ← getFn (G (FVarIdSet → T → T)) ``withTrackingZetaDeltaSet
  let withZS' ← getFn (G (FVarIdSet → T → T)) ``withZetaDeltaSet
  let zinfo : MetaM String := do
    let ctx ← read
    return s!"track {ctx.trackZetaDelta} set {ctx.zetaDeltaSet.toList.length} used {(← get).zetaDeltaFVarIds.toList.length}"
  let s : FVarIdSet := ({} : FVarIdSet).insert fvs[0]!.fvarId!
  IO.println (← withTZS' () ctl mon () {} zinfo)
  IO.println (← withTZS' () ctl mon () s zinfo)
  IO.println (← withZS' () ctl mon () {} zinfo)
  IO.println (← withZS' () ctl mon () s zinfo)
  let withoutMCtx' ← getFn (G (T → T)) ``withoutModifyingMCtx
  let m ← mkFreshExprMVar nat
  IO.println (← withoutMCtx' () ctl mon () do m.mvarId!.assign (mkNatLit 2); return s!"inside {← m.mvarId!.isAssigned}")
  IO.println s!"after {← m.mvarId!.isAssigned}"
  let withLocalDecls' ← getFn (Unit → NonScalar → NonScalar → Unit → NonScalar → Array (Name × BinderInfo × (Array Expr → TermElabM Expr)) → (Array Expr → T) → LocalDeclKind → T) ``withLocalDecls
  IO.println (← withLocalDecls' () ctl mon () inhS
    #[(`p, .implicit, fun _ => pure nat), (`q, .default, fun xs => mkEq xs[0]! xs[0]!)]
    (fun xs => do return s!"{xs.size}: {← ctxInfo} {← ppExpr (← inferType xs[1]!)}") .default)
  let withLocalDeclsD' ← getFn (Unit → NonScalar → NonScalar → Unit → NonScalar → Array (Name × (Array Expr → TermElabM Expr)) → (Array Expr → T) → LocalDeclKind → T) ``withLocalDeclsD
  IO.println (← withLocalDeclsD' () ctl mon () inhS #[(`r, fun _ => pure nat)] (fun _ => ctxInfo) .default)
  let withLocalDeclsDND' ← getFn (Unit → NonScalar → NonScalar → Unit → NonScalar → Array (Name × Expr) → (Array Expr → T) → LocalDeclKind → T) ``withLocalDeclsDND
  IO.println (← withLocalDeclsDND' () ctl mon () inhS #[(`s, nat), (`t, Lean.mkConst ``Bool)] (fun _ => ctxInfo) .default)
  IO.println (← withLocalDeclsDND' () ctl mon () inhS #[] (fun xs => return s!"empty {xs.size}") .default)
  -- MetaM-level entries
  let withReplace' ← getFn (Unit → FVarId → Expr → MetaM String → MetaM String) ``withReplaceFVarId
  withExistingLocalDecls decls do
    IO.println (← withReplace' () fvs[1]!.fvarId! (mkNatLit 0) ctxInfo)
  let isDefEqNCA' ← getFn (Expr → Expr → MetaM Bool) ``isDefEqNoConstantApprox
  let m2 ← mkFreshExprMVar (← mkArrow nat nat)
  IO.println (← isDefEqNCA' (mkApp m2 (mkNatLit 1)) (mkNatLit 1))
  IO.println s!"still unassigned: {(← instantiateMVars m2).isMVar}"
