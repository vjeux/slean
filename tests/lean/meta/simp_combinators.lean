import Lean
open Lean Meta Simp

/-! Simp.Types' SimpM combinators against Lean: withParent, withIncDischargeDepth, withInDSimp,
withSimpTheorems, withUserConfig / getUserConfig, withFreshCache, withPreservedCache,
withSimpIndexConfig and withSimpMetaConfig seen from inside the action, and restored after. -/

register_option my.simp.opt : Bool := { defValue := false, descr := "test" }

#eval show MetaM Unit from do
  let ctx ← Simp.mkContext
  let ((), _) ← SimpM.run ctx {} (Simp.mkDefaultMethodsCore #[]) do
    let c ← getContext
    IO.println s!"parent outside: {c.parent?.isSome}"
    Simp.withParent (mkNatLit 1) do
      IO.println s!"parent inside: {(← getContext).parent?.isSome}"
    Simp.withIncDischargeDepth <| Simp.withIncDischargeDepth do
      IO.println s!"discharge depth: {(← getContext).dischargeDepth}"
    Simp.withInDSimp do
      IO.println s!"inDSimp: {(← getContext).inDSimp}"
    IO.println s!"inDSimp after: {(← getContext).inDSimp}"
    Simp.withSimpTheorems #[{}, {}] do
      IO.println s!"simp theorems: {(← getContext).simpTheorems.size}"
    Simp.withUserConfig (fun o => o.setBool `my.simp.opt true) do
      IO.println s!"user config: {(← getUserConfig).getBool `my.simp.opt}"
    IO.println s!"user config after: {(← getUserConfig).getBool `my.simp.opt}"
    discard <| simp (← mkAppM ``Nat.add #[mkNatLit 0, mkNatLit 1])
    let sizeOf (c : Simp.Cache) := c.toList.length
    IO.println s!"cache: {sizeOf (← get).cache}"
    Simp.withFreshCache do
      IO.println s!"fresh cache: {sizeOf (← get).cache}"
    IO.println s!"cache after: {sizeOf (← get).cache}"
    Simp.withPreservedCache do
      discard <| simp (← mkAppM ``Nat.add #[mkNatLit 2, mkNatLit 1])
    IO.println s!"cache after preserved: {sizeOf (← get).cache}"
    Simp.withSimpMetaConfig do
      IO.println s!"meta transparency: {repr (← getTransparency)}"
    Simp.withSimpIndexConfig do
      IO.println s!"index transparency: {repr (← getTransparency)}"

/-! getUserConfigOption: the user config's value first, the options' value (or the default)
otherwise. -/
#eval show MetaM Unit from do
  let ctx ← Simp.mkContext
  let ((), _) ← SimpM.run ctx {} (Simp.mkDefaultMethodsCore #[]) do
    IO.println s!"default: {← getUserConfigOption maxRecDepth}"
    Simp.withUserConfig (fun o => maxRecDepth.set o 100) do
      IO.println s!"user config: {← getUserConfigOption maxRecDepth}"
  withOptions (fun o => maxRecDepth.set o 200) do
    let ((), _) ← SimpM.run ctx {} (Simp.mkDefaultMethodsCore #[]) do
      IO.println s!"options: {← getUserConfigOption maxRecDepth}"
