import Lean
/-!
spec 002 FR17: a mutual block's `deriving Inhabited` names its defaults `default_1`
(`Lean.IR.instInhabitedFnBody.default_1`, `instInhabitedAlt.default_1`); lean-derive generates them.
-/
open Lean IR

#eval! format (default : FnBody)
#eval! match (default : Alt) with
  | .ctor i b => s!"ctor {i.name} {i.cidx} {i.size} {i.usize} {i.ssize} {format b}"
  | .default b => s!"default {format b}"
