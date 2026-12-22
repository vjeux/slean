import Lean
open Lean Meta

/-! PPContext.runCoreM and runMetaM against Lean: the context and state they build (file name,
macro scope, name generator prefix, options, namespace, local context, metavariable context),
the result, and an exception turned into an IO error. -/

def mkPPContext : MetaM PPContext := do
  return { env := ← getEnv, mctx := ← getMCtx, lctx := ← getLCtx, opts := ← getOptions,
           currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }

namespace Foo.Bar
open Nat in
set_option pp.all true in
#eval show MetaM Unit from do
  let ppctx ← mkPPContext
  IO.println (← ppctx.runCoreM (do return (← read).fileName))
  IO.println (← ppctx.runCoreM (do return (← read).currMacroScope))
  IO.println (← ppctx.runCoreM (do return (← getNGen).namePrefix))
  IO.println (← ppctx.runCoreM (do return (← get).nextMacroScope))
  IO.println (← ppctx.runCoreM (do return (← getOptions).getBool `pp.all))
  IO.println (← ppctx.runCoreM (do return (← getCurrNamespace)))
  IO.println (← ppctx.runCoreM (do return (← getOpenDecls).length))
  IO.println (← ppctx.runCoreM (do return (← read).maxRecDepth))
  try
    let _ ← ppctx.runCoreM (throwError "bad" : CoreM Unit)
  catch e => IO.println s!"caught: {← e.toMessageData.toString}"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let ppctx ← mkPPContext
    IO.println (← ppctx.runMetaM (do return (← getLCtx).contains x.fvarId!))
    IO.println (← ppctx.runMetaM (do return (← m.mvarId!.isAssigned)))
    IO.println (← ppctx.runMetaM (do return toString (← ppExpr (mkApp2 (mkConst ``Nat.add) x m))))
    try
      let _ ← ppctx.runMetaM (throwError "meta bad" : MetaM Unit)
    catch e => IO.println s!"caught: {← e.toMessageData.toString}"
end Foo.Bar
