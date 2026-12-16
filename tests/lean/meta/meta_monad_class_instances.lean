import Lean
open Lean Meta

/-! MetaM's MonadLCtx, MonadMCtx, MonadEnv, AddMessageContext and MonadBacktrack instances,
which the module holds as globals (spec 002 FR16), through functions generic in the monad,
against Lean. -/

def lctxSize [Monad m] [MonadLCtx m] : m Nat := return (← getLCtx).numIndices
def mctxDepth [Monad m] [MonadMCtx m] : m Nat := return (← getMCtx).depth
def bumpMCtx [Monad m] [MonadMCtx m] : m Unit := modifyMCtx fun mctx => { mctx with depth := mctx.depth + 5 }
def hasNat [Monad m] [MonadEnv m] : m Bool := return (← getEnv).contains ``Nat
def setMainModule' [Monad m] [MonadEnv m] (n : Name) : m Unit :=
  modifyEnv fun env => env.setMainModule n
def ctxMsg [Monad m] [AddMessageContext m] (e : Expr) : m MessageData := addMessageContext m!"{e}"

#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => do
    IO.println s!"{← lctxSize} {← mctxDepth} {← hasNat}"
    bumpMCtx
    IO.println s!"{← mctxDepth}"
    let old := (← getEnv).mainModule
    setMainModule' `SleanTest
    IO.println s!"{(← getEnv).mainModule}"
    setMainModule' old
    IO.println s!"{← (ctxMsg a >>= (·.toString))}"
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let s ← Lean.MonadBacktrack.saveState
    m.mvarId!.assign (mkNatLit 1)
    IO.println s!"{← m.mvarId!.isAssigned}"
    Lean.MonadBacktrack.restoreState s
    IO.println s!"{← m.mvarId!.isAssigned}"
