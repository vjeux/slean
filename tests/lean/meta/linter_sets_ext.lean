import Lean
open Lean Linter

/-! `linterSetsExt` and `envLinterSnapshotExt` (Linter/Init.lean:57, 176), whose initFns batch 29
ports, against Lean: the builtin linter sets (linter.coreInternal), a declared linter set and its
effect on getLinterValue, and the extension's state. -/

register_linter_set linter.mySet :=
  linter.unusedVariables
  linter.missingDocs

#eval show CoreM Unit from do
  let st := linterSetsExt.getState (← getEnv)
  IO.println (st.merged.toList.map (fun (n, sets) => (n, sets.toList)) |>.filter (·.1 != `linter.coreInternal.internalModule))
  IO.println st.localEntries.size

set_option linter.mySet true in
#eval show CoreM Unit from do
  let o ← getLinterOptions
  IO.println [getLinterValue linter.missingDocs o, getLinterValue linter.unusedVariables o]

#eval show CoreM Unit from do
  let o ← getLinterOptions
  IO.println [getLinterValue linter.missingDocs o]
