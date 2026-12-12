import Lean
open Lean Meta

/-! MessageData.ofLazyM against Lean: the message runs its MetaM action in the pretty-printing
context, an exception becomes `[Error pretty printing: …]`, a missing context gives the fixed
message, and `hasSyntheticSorry` looks at the given expressions. -/

#eval show MetaM Unit from do
  logInfo (MessageData.ofLazyM (do return m!"hello {mkNatLit 1}") #[mkNatLit 1])
  logInfo (MessageData.ofLazyM (throwError "boom"))
  IO.println (← (MessageData.ofLazyM (pure "x")).toString)
  let s ← mkSorry (mkConst ``Nat) (synthetic := true)
  IO.println (MessageData.ofLazyM (pure "y") #[s]).hasSyntheticSorry
  IO.println (MessageData.ofLazyM (pure "y") #[mkNatLit 2]).hasSyntheticSorry
  IO.println (MessageData.ofLazyM (pure "y")).hasSyntheticSorry
