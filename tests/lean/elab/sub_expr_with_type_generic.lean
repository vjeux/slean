import Lean
/-! `Lean.PrettyPrinter.Delaborator.SubExpr.withType` through its generic symbol (the wrapper is not
specialized, so its instances reach the call as runtime values): the type it descends into,
computed by `Meta.inferType` as a `MetaM` action, and the position it records. -/
open Lean Meta PrettyPrinter.Delaborator

@[nospecialize, noinline]
def callWithType {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] [MonadLiftT MetaM m] (x : m String) : m String :=
  SubExpr.withType x

#eval show MetaM Unit from do
  for e in [mkConst ``Nat.zero, mkNatLit 3, mkConst ``Nat.succ, mkConst ``List.nil [Level.zero]] do
    let r ← (callWithType (m := ReaderT SubExpr MetaM) do
      let s ← read
      return s!"{← ppExpr s.expr} at {s.pos}").run (SubExpr.mkRoot e)
    logInfo m!"{e}: {r}"
