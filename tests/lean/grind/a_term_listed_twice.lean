import Lean
open Lean Meta Elab Tactic

/-!
spec 027 FR26: when `grind` takes in a lambda, it first makes the equations of function extensionality that the lambda can
be in, and these take the lambda in, too. Then it gets its node a second time, a class of its own with the next number, and
the goal's list has the term twice. Whoever goes through the list sees that: the classes in a message, `show_eqcs`, a
program that reads the goal, and `grind` itself after a program changed it. The output is reference Lean's.
-/

/-- The goal that `grind` leaves: the terms that are there twice, with their nodes, and how many terms and numbers there are. -/
def twice (goal : Grind.Goal) : MetaM Unit := do
  let es := goal.exprs.toArray
  let mut found := #[]
  for i in [0:es.size] do
    for j in [i+1:es.size] do
      if es[i]! == es[j]! then
        let n := (goal.getENode? es[i]!).get!
        found := found.push m!"{i} and {j}: {es[i]!}, number {n.idx}, generation {n.generation}, size {n.size}, \
          root {n.root}, parents {(goal.parents.find? { expr := es[i]! }).map (·.elems.length)}"
  logInfo m!"{es.size} terms, the next number {goal.nextIdx}, classes {goal.getEqcs.length}\n{MessageData.joinSep found.toList "\n"}"

def leaves (k : Grind.Goal → Grind.GrindM Unit) : TacticM Unit := do
  let mvarId ← getMainGoal
  let params ← Grind.mkDefaultParams {}
  withoutModifyingMCtx do
    Grind.GrindM.runAtGoal mvarId params fun goal => do
      let some goal ← Grind.solve goal | throwError "no goal is left"
      goal.mvarId.withContext (k goal)

variable (P : (Nat → Prop) → Prop) (a b c : Nat)

example (_ : P fun x => x < a) (_ : P fun x => x < b) (_ : (fun x => x < b) = fun x => x < a) : False := by
  run_tac leaves fun goal => twice goal
  grind

/-! Three of them, two in one class; the first has no other before it, and is there once. -/
example (_ : P fun x => x < a) (_ : P fun x => x < b) (_ : P fun x => c < x ∧ x ≠ a)
    (_ : (fun x => x < b) = fun x => x < a) : False := by
  run_tac leaves fun goal => twice goal
  grind

/-! Without the equations it's there once. -/
example (_ : P fun x => x < a) (_ : P fun x => x < b) (_ : (fun x => x < b) = fun x => x < a) : False := by
  grind -funext

/-- A classes' message has the class of two such functions twice, where the later one is its root. -/
inductive All (p : Nat → Prop) : List Nat → Prop
  | nil : All p []
  | cons : p n → All p ns → All p (n :: ns)

example (_ : All (fun x => x < a) []) (_ : All (fun x => a < x) []) (_ : All (fun x => x < b) [1])
    (_ : (fun x => a < x + 1) = fun x => x < b) : False := by
  run_tac leaves fun goal => twice goal
  grind [All]

/-! A program goes on with the goal, takes in another lambda, copies it before, and writes the list itself. -/
example (_ : P fun x => x < a) (_ : P fun x => x < b) : False := by
  run_tac leaves fun goal => do
    twice goal
    let nat := mkConst ``Nat
    let eq := mkApp3 (mkConst ``Eq [1]) nat (mkBVar 0) (← getLocalDeclFromUserName `c).toExpr
    let f := mkApp (← getLocalDeclFromUserName `P).toExpr (.lam `x nat eq .default)
    let (_, goal') ← Grind.GoalM.run goal do
      Grind.internalize (← Sym.shareCommon f) 0
    twice goal'
    twice goal
    let es := goal'.exprs.toArray
    let goal'' := { goal' with
      exprs := (es ++ es.toSubarray 0 3).toPArray', congrTable := unsafe unsafeCast goal'.congrTable }
    twice goal''
    let (n, goal'') ← Grind.GoalM.run goal'' do
      Grind.internalize (← Sym.shareCommon (mkNatLit 37)) 0
      return ((← Grind.getExprs).size, (← get).exprs.size)
    logInfo m!"{n}"
    twice goal''
  sorry

/-! `show_eqcs` in the interactive mode. -/
example (_ : P fun x => x < a) (_ : P fun x => b < x) (_ : (fun x => x < a) = fun x => b < x) (_ : P fun x => x = c)
    (_ : (fun x => x = c) = fun x => x < a) : False := by
  grind =>
    show_eqcs
    sorry

/-! With the older normalizer, which leaves other lambdas (seen in Lean's own `vcgenSepLogic.lean` with this option). -/
set_option backward.grind.normalizer false in
example (_ : P fun x => x < a) (_ : P fun x => x < b) (_ : P fun x => c < x ∧ x ≠ a)
    (_ : (fun x => x < b) = fun x => x < a) : False := by
  run_tac leaves fun goal => twice goal
  grind
