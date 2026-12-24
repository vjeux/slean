import Lean
/-!
spec 002 FR36: `grind`'s optional order instances of a type (`mkIsPreorderInst?` and its four like) come from `Meta.synthInstance?`, not from
`Sym.synthInstance?`: an unknown metavariable in the class ends the search with `isDefEqStuck`, and an instance registered for `Sym` alone isn't
one of them.
-/
open Lean Meta Grind

def said (x : GoalM (Option Expr)) : GoalM String := do
  let s ← getThe Meta.State
  let r ← try match ← x with | some e => pure s!"some {e}" | none => pure "none" catch e => match e with
    | .internal id _ => pure s!"throws {← id.getName}"
    | e => pure s!"throws {← e.toMessageData.toString}"
  set s
  return r

run_meta
  let params ← mkDefaultParams {}
  let nat := mkConst ``Nat
  let le := mkConst ``instLENat
  let lt := mkConst ``instLTNat
  let m ← mkFreshExprMVar (some (mkSort 1))
  let i ← mkFreshExprMVar (some (mkApp (mkConst ``LE [0]) nat))
  let lines ← GrindM.run (params := params) do
    let goal ← mkGoalCore (← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)).mvarId!
    (·.1) <$> GoalM.run goal do
      let mut out := #[]
      for (n, t) in [("Nat", nat), ("?m", m), ("Prop", mkSort 0)] do
        for (j, inst) in [("none", none), ("LE Nat", some le), ("?i", some i), ("LT Nat", some lt)] do
          out := out.push s!"{n} {j}: preorder {← said (mkIsPreorderInst? 0 t inst)}; partial {← said (mkIsPartialOrderInst? 0 t inst)}; linear {← said (mkIsLinearOrderInst? 0 t inst)}; linear preorder {← said (mkIsLinearPreorderInst? 0 t inst)}; lawful {← said (mkLawfulOrderLTInst? 0 t (some lt) inst)}"
      -- an instance that only `Sym` has
      let cls := mkApp2 (mkConst ``Std.IsPartialOrder [0]) (mkConst ``String) le
      Sym.registerInstance cls (mkConst `registered)
      out := out.push s!"registered: {← said (mkIsPartialOrderInst? 0 (mkConst ``String) le)}; Sym: {← said (Sym.synthInstance? cls)}"
      return out
  for l in lines do IO.println (l.replace (toString m) "?m")
