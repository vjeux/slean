import Lean
open Lean Meta

/-! DiscrTree's Inhabited instance against Lean: the default tree is empty. -/

#eval show MetaM Unit from do
  let d : DiscrTree Nat := default
  IO.println s!"default tree empty: {d.root.isEmpty}, values: {(← d.getMatch (mkNatLit 1)).size}"
