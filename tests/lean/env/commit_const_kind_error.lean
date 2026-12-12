import Lean
open Lean

/-!
`AddConstAsyncResult.commitConst` given a constant of another kind fails with Lean's error and, as
the compiled code does, releases the result before its checks: the main environment's tasks that
map the unresolved constant promise are freed before the promise, so no fallback constant is built
(spec 017 FR21).
-/

#eval show CoreM Unit from do
  let n := `Test.ind
  let res ← (← getEnv).addConstAsync n .induct
  let info : ConstantInfo := .defnInfo {
    name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0, hints := .opaque,
    safety := .safe }
  res.commitConst res.asyncEnv (info? := some info)
