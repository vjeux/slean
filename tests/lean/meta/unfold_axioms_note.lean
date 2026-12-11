import Lean
open Lean Meta

/-! mkUnfoldAxiomsNote against Lean outside a module: no note, and the diagnostics state is
left as it was. -/

#eval show MetaM Unit from do
  let before := (← get).diag.unfoldAxiomCounter.toList.length
  let msg ← mkUnfoldAxiomsNote (mkConst ``Nat) (mkConst ``Int)
  IO.println s!"note: '{← msg.toString}' diag unchanged: {(← get).diag.unfoldAxiomCounter.toList.length == before}"
