import Lean
open Lean Meta Elab Tactic

/-!
spec 003 FR27: a `grind` goal as a program sees it. slean keeps the goal's graph in a store of its own; what
`grind` leaves there, a program reads in the goal's fields and through Lean's own functions on them, and what
a program writes in the fields, `grind` goes on with. The output is reference Lean's.
-/

/-- What a program sees of a goal: its fields and the public functions on them. -/
def look (what : String) (goal : Grind.Goal) (e : Expr) : MetaM Unit := do
  let n? := goal.getENode? e
  let apps := goal.appMap.toList.map fun (_, l) => l.length
  logInfo m!"{what}, {e}: node {n?.isSome} idx {n?.map (·.idx)} generation {n?.map (·.generation)} \
    size {n?.map (·.size)} mt {n?.map (·.mt)}\n  root {goal.getRoot? e} class {goal.getEqc e} \
    parents {(goal.parents.find? { expr := e }).map fun ps => ps.elems}\n  exprs {goal.exprs.toList}\n  \
    apps {apps.foldl (· + ·) 0} parents {goal.parents.toList.length} next {goal.nextIdx} \
    congr {goal.congrTable.toList.length} indices {goal.indicesFound.toList.length} \
    classes {goal.getEqcs}"

def withGoal (k : Grind.Goal → Expr → Grind.GrindM Unit) : TacticM Unit := do
  let mvarId ← getMainGoal
  let params ← Grind.mkDefaultParams {}
  withoutModifyingMCtx do
    Grind.GrindM.runAtGoal mvarId params fun goal => do
      let some a := goal.exprs.toList.find? (·.isFVar) | throwError "no variable"
      k goal a

example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) : f b = c := by
  run_tac withGoal fun goal a => do
    look "made by grind" goal a
    -- changed by grind, beside a copy of it
    let (_, goal') ← Grind.GoalM.run goal do
      for e in goal.exprs do
        if e.isFVar then
          Grind.internalize (← Sym.shareCommon (mkApp (mkConst ``Nat.succ) e)) 0
    look "grind's change" goal' a
    look "the copy" goal a
  grind

example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) : f b = c := by
  run_tac withGoal fun goal a => do
    -- a node, a counter and a list changed by the program
    let n := (goal.getENode? a).get!
    let goal := { goal with
      enodeMap := goal.enodeMap.insert { expr := a } { n with generation := 7, mt := 3 }
      congrTable := unsafe unsafeCast goal.congrTable }
    look "a node changed" goal a
    let (r, goal) ← Grind.GoalM.run goal do
      let g ← Grind.getGeneration a
      modify fun s => { s with nextIdx := 100 }
      let e ← Sym.shareCommon (mkApp (mkConst ``Nat.succ) a)
      Grind.internalize e 2
      return (g, (← Grind.getENode e).idx, (← Grind.getENode a).mt)
    logInfo m!"{r}"
    look "grind went on" goal a
    -- the cell written in the middle of grind's functions
    let (r, goal) ← Grind.GoalM.run goal do
      let before := (← get).exprs.size
      Grind.internalize (← Sym.shareCommon (mkNatLit 37)) 0
      let after := (← get).exprs.size
      Grind.setENode a { (← Grind.getENode a) with generation := 9 }
      let s ← get
      let g := s.getGeneration a
      set { s with enodeMap := s.enodeMap.erase { expr := a }, congrTable := unsafe unsafeCast s.congrTable }
      return (before, after, g, ← Grind.alreadyInternalized a, (← Grind.getENode? a).isSome)
    logInfo m!"{r}"
    look "a node taken away" goal a
    let (r, _) ← Grind.GoalM.run goal do
      return (← Grind.alreadyInternalized a, (← get).exprs.size, (← Grind.getExprs).size)
    logInfo m!"{r}"
  grind

example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) : f b = c := by
  run_tac do
    -- one goal solved twice, then looked at
    withGoal fun goal a => do
      let r1 ← Grind.solve goal
      let r2 ← Grind.solve goal
      logInfo m!"{r1.isSome} {r2.isSome}"
      look "after both" goal a
    let r ← Grind.main (← getMainGoal) (← Grind.mkDefaultParams {})
    logInfo m!"{r.hasFailed}"

example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) : f b = c + 1 := by
  run_tac do
    let mvarId ← getMainGoal
    let params ← Grind.mkDefaultParams {}
    withoutModifyingMCtx do
      -- a goal that is left
      let r ← Grind.main mvarId params
      logInfo m!"{r.hasFailed}"
      if let some goal := r.failure? then
        for e in goal.exprs do
          if e.isFVar then look "what is left" goal e
    -- an action of the program's after one of grind's
    withGoal fun goal _ => do
      let act : Grind.Action := fun goal _ kp => do
        look "in an action" goal goal.exprs[0]!
        kp goal
      match ← (Grind.Action.andThen Grind.Action.skip act).run goal with
      | .closed _ => logInfo "closed"
      | .stuck gs =>
        logInfo m!"{gs.length}"
        for g in gs do look "stuck" g g.exprs[0]!
  sorry

section
open Grind

/-- One field at a time, each read by itself. -/
def lookAt (what : String) (x : GoalM MessageData) : GoalM Unit := do
  let m ← try x catch e => pure m!"throws {e.toMessageData}"
  logInfo m!"{what}: {m}"
def report : GoalM Unit := do
  let g ← get
  lookAt "exprs" (return m!"{g.exprs.toArray}")
  lookAt "number of nodes in enodeMap" (return m!"{(g.enodeMap.foldl (fun n _ _ => n + 1) 0 : Nat)}")
  lookAt "roots in enodeMap" (return m!"{(g.enodeMap.toList.map fun (k, n) => m!"{k.expr} ↦ {n.root}").toArray.size}")
  lookAt "find? in enodeMap" (return m!"{(g.enodeMap.find? { expr := ← getTrueExpr }).map (·.root)}")
  lookAt "getENode?" (return m!"{(g.getENode? (← getTrueExpr)).map (·.root)}")
  lookAt "hasSameRoot" (return m!"{g.hasSameRoot (← getTrueExpr) (← getFalseExpr)}")
  lookAt "getRoot?" (return m!"{g.getRoot? (← getTrueExpr)}")
  lookAt "getExprs" (return m!"{(← getExprs).toArray.size}")
  lookAt "getEqc" (return m!"{(g.getEqc (← getTrueExpr)).length}")
  lookAt "getEqcs" (return m!"{g.getEqcs.length}")
  lookAt "parents" (return m!"{(g.parents.foldl (fun n _ _ => n + 1) 0 : Nat)}")
  lookAt "congrTable" (return m!"{(g.congrTable.fold (fun n _ => n + 1) 0 : Nat)}")
  lookAt "appMap" (return m!"{(g.appMap.toList.map fun (_, es) => es.length).toArray.qsort (· < ·)}")
  lookAt "indicesFound" (return m!"{(g.indicesFound.fold (fun n _ => n + 1) 0 : Nat)}")
  lookAt "nextIdx" (return m!"{g.nextIdx}")
  lookAt "facts" (return m!"{g.facts.toArray}")
  lookAt "inconsistent" (return m!"{g.inconsistent}")
elab "look_at_goal" : tactic => do
  let params ← mkDefaultParams {}
  let mvarId ← Elab.Tactic.getMainGoal
  withoutModifyingMCtx <| GrindM.runAtGoal mvarId params fun goal => do
    discard <| GoalM.run goal report
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by
  look_at_goal
  rw [h]
end

/-! Lean's own `Goal.getENode?`, which the compiler copies into this module. -/

open Grind in
elab "ask_a_goal" : tactic => do
  let params ← mkDefaultParams {}
  let mvarId ← Elab.Tactic.getMainGoal
  withoutModifyingMCtx <| GrindM.runAtGoal mvarId params fun goal => do
    let t ← getTrueExpr
    logInfo m!"{(goal.getENode? t).map (·.root)}"
example (a b : Nat) (h : a = b) : b = a := by
  ask_a_goal
  exact h.symm

/-! A goal made by `runAtGoal` in `MetaM`. -/

open Grind in
run_meta do
  let m ← mkFreshExprMVar (← mkEq (mkNatLit 1) (mkNatLit 1))
  let params ← mkDefaultParams {}
  let s ← GrindM.runAtGoal m.mvarId! params fun goal => do
    let (_, goal) ← GoalM.run goal do
      let e ← shareCommon (← mkAppM ``Nat.add #[mkNatLit 3, mkNatLit 4])
      internalize e 0
    return s!"{goal.exprs.toList.length} {goal.parents.toList.length} {goal.congrTable.toList.length} {goal.appMap.toList.length} {goal.nextIdx}"
  logInfo m!"{s}"

open Grind in
run_meta do
  let m ← mkFreshExprMVar (← mkEq (mkNatLit 1) (mkNatLit 1))
  let params ← mkDefaultParams {}
  let n ← GrindM.runAtGoal m.mvarId! params fun goal => do
    let (_, goal) ← GoalM.run goal do
      let e ← shareCommon (← mkAppM ``Nat.succ #[mkNatLit 3])
      internalize e 0
    return goal.enodeMap.toList.length
  logInfo m!"{decide (n > 0)}"
