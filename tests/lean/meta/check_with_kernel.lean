import Lean
open Lean Meta

/-! checkWithKernel against Lean: a well-typed term (with an assigned metavariable instantiated
first) passes, an ill-typed application fails with the kernel's message. -/

#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  m.mvarId!.assign (mkNatLit 2)
  checkWithKernel (← mkAppM ``Nat.succ #[m])
  IO.println "ok"
  try
    checkWithKernel (mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true))
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
