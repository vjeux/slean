import Lean
open Lean Meta

/-! recordSynthPendingFailure against Lean: nothing recorded without diagnostics, one entry per
type with them on (a repeated type is not recorded twice), and the recorded messages. -/

#eval show MetaM Unit from do
  recordSynthPendingFailure (mkConst ``Nat)
  IO.println s!"off: {(← get).diag.synthPendingFailures.toList.length}"
  withOptions (fun o => o.setBool `diagnostics true) do
    recordSynthPendingFailure (mkConst ``Nat)
    recordSynthPendingFailure (mkConst ``Bool)
    recordSynthPendingFailure (mkConst ``Nat)
    let fs := (← get).diag.synthPendingFailures
    IO.println s!"on: {fs.toList.length}"
    for (k, v) in fs.toList do
      IO.println s!"{k} ↦ {← v.toString}"
