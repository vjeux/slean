import Lean
open Lean Meta

/-! FVarId.hasForwardDeps against Lean: a later type that mentions the variable, an unrelated
later declaration, the last declaration, and a let whose value (but not type) mentions it,
dependent and nondependent. -/

#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `z (mkConst ``Nat) fun z => do
    IO.println s!"x={← x.fvarId!.hasForwardDeps} z={← z.fvarId!.hasForwardDeps}"
    withLocalDeclD `h (← mkEq x x) fun h => do
      IO.println s!"x={← x.fvarId!.hasForwardDeps} z={← z.fvarId!.hasForwardDeps} h={← h.fvarId!.hasForwardDeps}"
    withLetDecl `l (mkConst ``Nat) z fun l => do
      IO.println s!"let: z={← z.fvarId!.hasForwardDeps} l={← l.fvarId!.hasForwardDeps}"
    withLetDecl `l (mkConst ``Nat) z (nondep := true) fun l => do
      IO.println s!"nondep let: z={← z.fvarId!.hasForwardDeps} l={← l.fvarId!.hasForwardDeps}"
