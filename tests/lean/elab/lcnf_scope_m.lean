import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.ScopeM's ports, called from Lean in `ScopeM`: `isInScope` before
and after `addToScope`, of a variable never added, after `clearScope`, and after `setScope` restores
the scope `getScope` saved.
-/

open Lean Compiler LCNF

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩

#eval show CoreM Unit from do
  let r ← CompilerM.run do
    let act : ScopeM (List Bool) := do
      let a ← ScopeM.isInScope x
      ScopeM.addToScope x
      let b ← ScopeM.isInScope x
      let c ← ScopeM.isInScope y
      let s ← ScopeM.getScope
      ScopeM.clearScope
      let d ← ScopeM.isInScope x
      ScopeM.setScope s
      let e ← ScopeM.isInScope x
      return [a, b, c, d, e]
    act.run' {}
  IO.println s!"scope: {r}"
