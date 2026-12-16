import Lean
open Lean Meta

/-! Meta.Basic's scoped combinators reached from compiled code: withPrimedNames,
withInstImplicitAsImplicit/withNewBinderInfos, withMCtx, mapError, withLocalInstances and
withExistingLocalDecls, against Lean. -/

#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDecl `inst .instImplicit (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)) fun i => do
    withPrimedNames #[a] do
      IO.println s!"{(← a.fvarId!.getDecl).userName} {(← i.fvarId!.getDecl).userName}"
    IO.println s!"{(← a.fvarId!.getDecl).userName}"
    withInstImplicitAsImplicit #[a, i] do
      IO.println s!"{repr (← i.fvarId!.getBinderInfo)} {repr (← a.fvarId!.getBinderInfo)}"
    IO.println s!"{repr (← i.fvarId!.getBinderInfo)} {(← getLocalInstances).size}"
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let saved ← getMCtx
    m.mvarId!.assign (mkNatLit 2)
    withMCtx saved do
      IO.println s!"{← m.mvarId!.isAssigned}"
    IO.println s!"{← m.mvarId!.isAssigned}"
    try
      mapError (f := fun msg => m!"wrapped: {msg}") (throwError "inner")
    catch ex => IO.println s!"{← ex.toMessageData.toString}"
    let d ← i.fvarId!.getDecl
    withLocalInstances [d] do IO.println s!"{(← getLocalInstances).size}"
