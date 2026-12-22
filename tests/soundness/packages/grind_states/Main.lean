import Lean
open Lean Meta

/-! A program that makes a goal, reads it, changes it and lets `grind` solve it. -/

/-- How much the goal's fields have. -/
def seen (g : Grind.Goal) : List Nat :=
  [g.nextIdx, g.exprs.size, g.enodeMap.toList.length, g.parents.toList.length, g.congrTable.toList.length,
    g.appMap.toList.length, g.indicesFound.toList.length, g.ematch.preInstances.toList.length]

def work : MetaM Unit := do
  let nat := mkConst ``Nat
  withLocalDeclsDND #[(`a, nat), (`b, nat), (`f, ← mkArrow nat nat)] fun xs => do
    let h ← mkEq xs[0]! xs[1]!
    withLocalDeclD `h h fun _ => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp xs[2]! xs[0]!) (mkApp xs[2]! xs[1]!))
      let params ← Grind.mkDefaultParams {}
      Grind.GrindM.runAtGoal m.mvarId! params fun goal => do
        IO.println s!"{seen goal}"
        let (n, goal') ← Grind.GoalM.run goal do
          Grind.internalize (← Sym.shareCommon (mkApp xs[2]! (mkNatLit 3))) 0
          return seen (← get)
        IO.println s!"{n} {seen goal'} {seen goal}"
        let left ← Grind.solve goal'
        IO.println s!"solved {left.isNone}"
      let s ← Sym.SymM.run do
        discard <| Sym.shareCommon (mkNatLit 3)
        return (← get).share.set.toList.length
      IO.println s!"{s}"

unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "x", fileMap := default }
  discard <| (work.run').toIO ctx { env }
