import Lean
/-!
spec 002 FR36: `Goal.getEqc` in a goal that a program made itself, where the ring of a class leads to a term that has no node: Lean gives the terms up to there.
(slean's walk around the ring never came back.)
-/
open Lean Meta Grind

/-- `k` in a goal with the nodes `a` and `c`, where what comes after `a` in its class is `next a b c` (`b` has no node). -/
def ring (next : Expr → Expr → Expr → Expr) (k : Expr → GoalM Unit) : MetaM Unit := do
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => withLocalDeclD `c (mkConst ``Nat) fun c => do
    let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    let act : GrindM Unit := do
      discard <| GoalM.run (← mkGoalCore g.mvarId!) do
        let a ← shareCommon a
        let b ← shareCommon b
        let c ← shareCommon c
        internalize a 0
        internalize c 0
        setENode a { (← getENode a) with next := next a b c }
        setENode c { (← getENode c) with next := b }
        k a
    discard <| act.run (← mkDefaultParams {})

def shown (es : List Expr) : MessageData := m!"{es.length}: {es}"
run_meta ring (fun a _ _ => a) fun a => do logInfo (shown (← getEqc a))
run_meta ring (fun _ b _ => b) fun a => do logInfo (shown (← getEqc a))
run_meta ring (fun _ _ c => c) fun a => do logInfo (shown (← getEqc a))
run_meta ring (fun _ _ c => c) fun a => do logInfo (shown (← getEqc a (sort := true)))
run_meta ring (fun _ _ c => c) fun a => do logInfo (shown ((← get).getEqc a))
run_meta ring (fun _ b _ => b) fun a => do logInfo m!"{(Arith.assignEqc (← get) a 3 {}).toList}"
