import Lean
/-!
spec 017 FR4 (Lean's environment semantics, olean/db's ExtraModUses port): the
dictionary-passing `recordIndirectModUse` and `recordExtraModUseFromDecl`, run in CoreM and
MetaM, record each use once and trace it under `extraModUses`.
-/
open Lean Meta

set_option trace.extraModUses true in
#eval show CoreM Unit from do
  recordIndirectModUse "test" `Nat.add
  recordIndirectModUse "test" `Nat.add
  recordIndirectModUse "other" `Nat.add
  let es := indirectModUseExt.getEntries (asyncMode := .mainOnly) (← getEnv)
  IO.println (es.map fun e => (e.kind, e.declName))

set_option trace.extraModUses true in
#eval show MetaM Unit from do
  recordExtraModUseFromDecl `Nat.add false
  recordExtraModUseFromDecl `Nat.add false
  recordExtraModUseFromDecl `Lean.Meta.whnf true
  recordExtraModUseFromDecl `noSuchDecl true

#eval show CoreM Unit from do
  recordIndirectModUse "quiet" `List.map
  recordExtraModUseFromDecl `List.map false
  IO.println "done"
