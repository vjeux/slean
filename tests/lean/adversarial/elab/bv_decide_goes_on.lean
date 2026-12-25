module
public meta import Lean
public meta import Std.Tactic.BVDecide
import all Lean.Meta.Tactic.BVDecide.Normalize.Enums
import all Lean.Meta.Tactic.Grind.Types
/-!
spec 002 FR36: where `bv_decide` and `grind` say `unreachable!` or `xs[i]!` and Lean goes on: an enumeration that is a definition, and a goal
without any solver's state.
-/
open Lean Meta Elab Tactic BVDecide Lean.Meta.Tactic.BVDecide

meta section

/-- What an action gives, or throws. -/
def told (name : String) (x : MetaM String) : MetaM Unit := do
  let s ← try x catch e => pure s!"throws {(← e.toMessageData.toString).take 160}"
  IO.println s!"{name}: {s}"
def grinding (x : Grind.GrindM α) : MetaM α := do Grind.GrindM.run (params := ← Grind.mkDefaultParams {}) x
def bv (n : Nat) := mkApp (mkConst ``BitVec) (mkNatLit n)
def packed (w v : Nat) : Std.Tactic.BVDecide.BVExpr.PackedBitVec := ⟨BitVec.ofNat w v⟩
def tactic : TacticContext := { exprDef := `e, certDef := `c, reflectionDef := `r, solver := "", lratPath := "", config := {} }

/-! What a value of `v.enumToBitVec` says of `v`: where the enumeration is one, and where it's a definition, whose function only a program can
add, since the name is reserved. -/

end

inductive Color where | red | green | blue
def Defined := BitVec 3

meta section

run_meta do
  let type := mkForall `x .default (mkConst ``Defined) (bv 3)
  let value := mkLambda `x .default (mkConst ``Defined) (.bvar 0)
  addDecl <| .defnDecl <| mkDefinitionValEx (mkPrivateName (← getEnv) (``Defined ++ `enumToBitVec)) [] type value .abbrev .safe [``Defined]
  for enum in [``Color, ``Defined] do
    withLocalDeclD `v (mkConst enum) fun v => do
      let f ← if enum == ``Color then Normalize.getEnumToBitVecFor enum else pure (mkPrivateName (← getEnv) (enum ++ `enumToBitVec))
      for value in [packed 2 2, packed 3 7] do
        told s!"explainCounterExampleQuality, {enum}, {value.bv}" do
          let g ← mkFreshExprMVar (mkConst ``False)
          let cex : CounterExample := { goal := g.mvarId!, unusedHypotheses := {}, equations := #[(mkApp (mkConst f) v, value), (v, value)] }
          return s!"{← (← explainCounterExampleQuality cex).toString}"

/-! A goal that no solver has a state in. -/

run_meta do
  let g ← mkFreshExprMVar (mkConst ``False)
  let stateless : Grind.Goal := { (default : Grind.Goal) with mvarId := g.mvarId! }
  let ask {σ : Type} (name : String) (ext : Grind.SolverExtension σ) : MetaM Unit :=
    told s!"getState, {name}" (grinding do let (_, _) ← Grind.GoalM.run stateless do { discard <| ext.getState }; return "goes on")
  ask "ac" Grind.AC.acExt
  ask "rings" Grind.Arith.CommRing.ringExt
  ask "cutsat" Grind.Arith.Cutsat.cutsatExt
  ask "linear" Grind.Arith.Linear.linearExt
  ask "orders" Grind.Order.orderExt
  told "bvDecide'" (grinding do discard <| bvDecide' (.grindTarget stateless) tactic; return "done")
  told "bvDecide" (grinding do discard <| Lean.Meta.Tactic.BVDecide.bvDecide (.grindTarget stateless) tactic; return "done")
  told "evalBvTrace" (grinding do discard <| BVTrace.evalBvTrace (.grindTarget stateless) tactic; return "done")
  told "evalBvCheck" (grinding do BVCheck.evalBvCheck (.grindTarget stateless) tactic (pure ()); return "done")
  told "bvDecide', a goal of its own" (grinding do discard <| bvDecide' (.mvarIdTarget g.mvarId!) tactic; return "done")
