import Lean

/-! Goals that code of `simp`'s own makes under a binder: past the binder each is a metavariable with a delayed
assignment, and the terms that name it, or stand beside it, go on being handed to that code. -/

open Lean Meta Elab Tactic

def h (n : Nat) : Nat := n
def k (n : Nat) : Nat := n

/-- `e` as a new goal `?v`, with a second goal `?p` for `e = ?v`. -/
def asGoal (e : Expr) : MetaM Simp.Result := do
  let v ← mkFreshExprSyntheticOpaqueMVar (mkConst ``Nat) `v
  let p ← mkFreshExprSyntheticOpaqueMVar (← mkEq e v) `p
  return { expr := v, proof? := some p }

def parentOf (e : Expr) : SimpM Unit := do
  if let some p := (← Simp.getContext).parent? then
    if p.hasExprMVar then logInfo m!"{e} in {p}"

/-- `goal` simplified by `r`: the result, the goals of the proof, and the rest admitted. -/
def goalsOf (goal : MVarId) (r : Simp.Result) : TacticM Unit := do
  logInfo m!"{r.expr}"
  for g in ← getMVarsNoDelayed (← instantiateMVars (← r.getProof)) do
    logInfo m!"{g}"
  admitGoal goal

/-! A method gets every term, those that name such a goal too. -/

elab "goals_of_a_method" : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext {} #[] (← getSimpCongrTheorems)
  let pre : Simp.Simproc := fun e => do parentOf e; return .continue
  let post : Simp.Simproc := fun e => do
    if e.isAppOfArity ``h 1 then return .visit (← asGoal e) else return .continue
  goalsOf goal (← Simp.main (← goal.getType) ctx (methods := { pre, post })).1

example : ∀ x : Nat, h x + 0 = x := by goals_of_a_method

/-! A simproc gets only its own terms, whose neighbour is such a goal. -/

simproc_decl toGoal (h _) := fun e => return .visit (← asGoal e)
simproc_decl onK (k _) := fun e => do parentOf e; return .continue

elab "goals_of_a_simproc" : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext {} #[] (← getSimpCongrTheorems)
  let s ← (← ({} : Simprocs).add ``toGoal false).add ``onK false
  goalsOf goal (← Meta.simp (← goal.getType) ctx #[s]).1

example : ∀ x : Nat, h x + k x = x + x := by goals_of_a_simproc
example (f : Nat → Nat) : (fun x => h x + k x) = f := by goals_of_a_simproc

/-! A goal that gets its value at a later term, past the binder it was made under. -/

elab "goals_given_later" : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext {} #[] (← getSimpCongrTheorems)
  let made ← IO.mkRef (#[] : Array (MVarId × MVarId × Expr))
  let post : Simp.Simproc := fun e => do
    if e.isAppOfArity ``h 1 then
      let r ← asGoal e
      made.modify (·.push (r.expr.mvarId!, r.proof?.get!.mvarId!, e.appArg!))
      return .visit r
    if e.isAppOfArity ``k 1 then
      for (v, p, t) in ← made.get do
        unless ← v.isAssigned do
          v.assign t
          p.assign (← p.withContext (mkEqRefl t))
    return .continue
  goalsOf goal (← Simp.main (← goal.getType) ctx (methods := { post })).1

example : (∀ x : Nat, h x + 0 = x) ∧ k 2 = 2 := by goals_given_later
