import Lean
open Lean Meta Simp

/-! Simp.withDischarger, getMethods and modifyDiag against Lean: the discharger and its flag
seen through getMethods inside the action (and the cache fresh there), and modifyDiag only
taking effect with diagnostics on. -/

#eval show MetaM Unit from do
  let ctx ← Simp.mkContext
  let ((), _) ← SimpM.run ctx {} (Simp.mkDefaultMethodsCore #[]) do
    IO.println s!"well-behaved outside: {(← getMethods).wellBehavedDischarge}"
    discard <| simp (← mkAppM ``Nat.add #[mkNatLit 0, mkNatLit 1])
    Simp.withDischarger (fun _ => return some (mkConst ``True.intro)) false do
      let ms ← getMethods
      IO.println s!"well-behaved inside: {ms.wellBehavedDischarge}"
      IO.println s!"discharged: {(← ms.discharge? (mkConst ``True)).isSome}"
      IO.println s!"cache inside: {(← get).cache.toList.length}"
    IO.println s!"cache after: {(← get).cache.toList.length}"
    Simp.modifyDiag fun d => { d with usedThmCounter := d.usedThmCounter.insert (.decl ``Nat.add_zero) 5 }
    IO.println s!"diag (off): {(← get).diag.usedThmCounter.toList.length}"
  withOptions (fun o => o.setBool `diagnostics true) do
    let ctx ← Simp.mkContext
    let ((), _) ← SimpM.run ctx {} (Simp.mkDefaultMethodsCore #[]) do
      Simp.modifyDiag fun d => { d with usedThmCounter := d.usedThmCounter.insert (.decl ``Nat.add_zero) 5 }
      IO.println s!"diag (on): {(← get).diag.usedThmCounter.toList.length}"

/-! withInDSimpWithCache: the dsimp cache handed to the action (taken out of the state), inDSimp
inside, and the returned cache put back. -/
#eval show MetaM Unit from do
  let ctx ← Simp.mkContext
  let ((), _) ← SimpM.run ctx {} (Simp.mkDefaultMethodsCore #[]) do
    let e ← mkAppM ``Nat.add #[mkNatLit 0, mkNatLit 1]
    let () ← Simp.withInDSimpWithCache fun cache => do
      IO.println s!"cache given: {cache.size}, state cache: {(← get).dsimpCache.size}, inDSimp: {(← getContext).inDSimp}"
      return ((), cache.insert e e)
    IO.println s!"cache after: {(← get).dsimpCache.size}"
    let n ← Simp.withInDSimpWithCache fun cache => return (cache.size, cache)
    IO.println s!"second call sees: {n}"
