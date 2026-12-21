import Lean
open Lean Meta Elab Tactic

/-!
spec 003 FR27: the goals of the case splits a `grind` goal is in (`GoalState.goalStack`), as a program sees them
from inside the splits: each has every field, as Lean's `grind` leaves it, and `grind` goes on with one that the
program changed. The output is reference Lean's.
-/

namespace Stack
open Grind

/-- What the state `s` says, a number a field. -/
def fields (s : GoalState) : MetaM (List (String × MessageData)) := do
  let node (n : ENode) : MessageData :=
    m!"{n.self}: next {n.next} root {n.root} idx {n.idx} generation {n.generation} mt {n.mt} size {n.size} proof {n.proof?.isSome}"
  let nodes := s.enodeMap.toList.toArray.map (·.2) |>.qsort (·.idx < ·.idx)
  let sorted (ms : List MessageData) : MetaM MessageData := do
    let ss ← ms.toArray.mapM fun m => do (← addMessageContext m).toString
    return m!"{ss.qsort (· < ·)}"
  return [
    ("exprs", m!"{s.exprs.toArray}"),
    ("nodes", MessageData.joinSep (nodes.toList.map node) "\n    "),
    ("parents", ← sorted (s.parents.toList.map fun (k, ps) => m!"{k.expr} in {ps.parents}")),
    ("congruences", ← sorted (s.congrTable.toList.map fun k => m!"{k.e}")),
    ("applications", ← sorted (s.appMap.toList.map fun (_, es) => m!"{es}")),
    ("indices", m!"{s.indicesFound.toList.length}"),
    ("next", m!"{s.nextIdx}"),
    ("facts", m!"{s.facts.toArray}"),
    ("instances", m!"{s.ematch.preInstances.toList.length}"),
    ("splits", m!"{s.split.trace.length} of depth {s.goalStack.size}")]

def look (what : String) (goal : Goal) : MetaM Unit := do
  logInfo m!"{what}: depth {goal.goalStack.size}"
  for (mvarId, s) in goal.goalStack, depth in [0:goal.goalStack.size] do
    mvarId.withContext do
      for (name, m) in ← fields s do
        logInfo m!"depth {depth}, {name}: {m}"

/-- An action of the program's between two of `grind`'s: the goal stays as it is. -/
def reads (what : String) : Action := fun goal _ kp => do
  look what goal
  kp goal

/-- What is at each depth of `goal`, by `grind`'s own function. -/
def atEachDepth (what : String) : Action := fun goal _ kp => do
  let (r, goal) ← GoalM.run goal do
    (List.range (← getGoalStackDepth)).mapM fun d => do
      let g ← getGoalAtDepth d
      return (d, g.exprs.size, g.nextIdx, ← g.exprs.toList.mapM fun e => return (g.getRoot? e).isSome)
  logInfo m!"{what}: {r.map fun (d, n, i, all) => (d, n, i, all.all id)}"
  kp goal

/-- The enclosing goals with another next number, and without the last term's node. -/
def changes : Action := fun goal _ kp => do
  kp { goal with goalStack := goal.goalStack.map fun (id, s) =>
    let last := s.exprs.toArray.back!
    (id, { s with nextIdx := s.nextIdx + 1000, enodeMap := s.enodeMap.erase { expr := last },
                  congrTable := unsafe unsafeCast s.congrTable }) }

def run (mvarId : MVarId) (act : Action) : MetaM Unit := do
  let params ← mkDefaultParams {}
  withoutModifyingMCtx <| GrindM.runAtGoal mvarId params fun goal => do
    match ← act.run goal with
    | .closed _ => logInfo "closed"
    | .stuck gs =>
      logInfo m!"left: {gs.length}, depths {gs.map (·.goalStack.size)}"

def start : Action := Action.intros 0 >> Action.assertAll
end Stack

open Grind Stack

example (a b c : Nat) (p q r : Prop) (f : Nat → Nat) (h₁ : a = b ∨ p) (h₂ : f a = c ∨ q) (h₃ : f b = c ∨ r) : False := by
  run_tac do
    let g ← getMainGoal
    -- one split, then two
    run g (start >> Action.splitNext (stopAtFirstFailure := true) >> reads "in one split" >>
      Action.splitNext (stopAtFirstFailure := true) >> reads "in two")
  sorry

example (a b c : Nat) (p q r : Prop) (f : Nat → Nat) (h₁ : a = b ∨ p) (h₂ : f a = c ∨ q) (h₃ : f b = c ∨ r) : False := by
  run_tac do
    let g ← getMainGoal
    run g (start >> Action.splitNext (stopAtFirstFailure := false) >> atEachDepth "one" >> changes >>
      Action.splitNext (stopAtFirstFailure := false) >> atEachDepth "two" >> reads "after a change" )
  sorry

/-! Splits of `grind`'s own search, with no program between them: where it closes a case without the case's
hypothesis, `grind` asks a program whether the script it has closes the goal of the split too. That goal has the
splits above it, each as it was when `grind` split it. -/

example (f : Int → Int) (x : Int) (p q r s : Prop) (_ : p ∨ q) (_ : r ∨ s) (_ : 1 ≤ x) (_ : x ≤ 2) (_ : f 1 = 0)
    (_ : f 2 = 0) (_ : f x ≠ 0) : False := by
  run_tac do
    let g ← getMainGoal
    let params ← mkDefaultParams { trace := true }
    -- what is logged while `grind` asks is dropped
    let asked ← IO.mkRef (#[] : Array Goal)
    let ask (goal : Goal) (_ : TSyntax `grind) : GrindM (List Goal) := do
      asked.modify (·.push goal)
      return [goal]
    withoutModifyingMCtx <| GrindM.runAtGoal g params (evalTactic? := some ask) fun goal => do
      logInfo m!"{(← Grind.solve goal).isSome}"
      for goal in (← asked.get)[0:4] do
        look "asked" goal
  grind

/-! The proofs of an unsatisfiable problem go back to the enclosing goals (`withGoalAtDepth`), with a program's
action between the splits. -/

example (x y z : Int) (p q : Prop) (h₁ : 2 * x + 3 * y = z ∨ p) (h₂ : x + y ≤ 3 ∨ q) (h₃ : ¬ p) (h₄ : ¬ q) (h₅ : 5 ≤ x)
    (h₆ : z = 2 * x + 3 * y + 1 ∨ y ≥ 0) : False := by
  run_tac do
    let g ← getMainGoal
    let params ← mkDefaultParams {}
    let step : Action := Action.splitNext >> reads "lia"
    GrindM.runAtGoal g params fun goal => do
      let r ← (start >> Action.loop 5 (Action.lia <|> step)).run goal
      match r with
      | .closed _ => logInfo "closed"
      | .stuck gs => logInfo m!"left: {gs.length}"
