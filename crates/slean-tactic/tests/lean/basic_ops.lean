import Lean
-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
/-!
Differential test of the port of `Lean.Elab.Tactic.Basic`'s goal operations
(crates/slean-tactic/src/elab/tactic/basic.rs). Each `SleanTactic` declaration is a Rust entry
point (crates/slean-tactic/src/selftest.rs) running the port; its counterpart is Lean's function
(the compiled original under `SLEAN_RUST=none`, the generated entry otherwise). Both run from the
same state in `TacticM` on goal lists with assigned, unassigned, tagged and untagged goals, and
must agree on their results, exceptions, the goal list afterwards (with tags and contexts) and
the assignments.
-/
open Lean Meta Elab Tactic

namespace SleanTactic
@[extern "l_SleanTactic_getMainGoal"] opaque getMainGoal : TacticM MVarId
@[extern "l_SleanTactic_popMainGoal"] opaque popMainGoal : TacticM MVarId
@[extern "l_SleanTactic_getUnsolvedGoals"] opaque getUnsolvedGoals : TacticM (List MVarId)
@[extern "l_SleanTactic_replaceMainGoal"] opaque replaceMainGoal (gs : List MVarId) : TacticM Unit
@[extern "l_SleanTactic_pushGoals"] opaque pushGoals (gs : List MVarId) : TacticM Unit
@[extern "l_SleanTactic_appendGoals"] opaque appendGoals (gs : List MVarId) : TacticM Unit
@[extern "l_SleanTactic_getMainTag"] opaque getMainTag : TacticM Name
@[extern "l_SleanTactic_getMainTarget"] opaque getMainTarget : TacticM Expr
@[extern "l_SleanTactic_done"] opaque done : TacticM Unit
@[extern "l_SleanTactic_focus"] opaque focus (x : TacticM Unit) : TacticM Unit
@[extern "l_SleanTactic_focusAndDone"] opaque focusAndDone (x : TacticM Unit) : TacticM Unit
@[extern "l_SleanTactic_withMainContext"] opaque withMainContext (x : TacticM Unit) : TacticM Unit
@[extern "l_SleanTactic_tryTactic"] opaque tryTactic (x : TacticM Unit) : TacticM Bool
@[extern "l_SleanTactic_tagUntaggedGoals"]
opaque tagUntaggedGoals (parent suffix : Name) (gs : List MVarId) : TacticM Unit
@[extern "l_SleanTactic_closeMainGoal"]
opaque closeMainGoal (n : Name) (val : Expr) (check : Nat) : TacticM Unit
@[extern "l_SleanTactic_evalTacticAt"]
opaque evalTacticAt (stx : Syntax) (g : MVarId) : TacticM (List MVarId)
end SleanTactic

def parseTerm (s : String) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term s with
    | .ok stx => pure stx
    | .error e => throwError e
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def parseTactic (s : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `tactic s with
    | .ok stx => pure stx
    | .error e => throwError e

/-- The goal list: each goal's tag, whether it is assigned, and its pretty-printed form. -/
def showGoals (gs : List MVarId) : MetaM String := do
  let mut out := ""
  for g in gs do
    let assigned ← g.isAssigned
    out := out ++ s!"\n[{← g.getTag}{if assigned then " (assigned)" else ""}] {← ppGoal g}"
  return out

/-- Goals: `main : 1 = 1`, an untagged `True`, `h : 2 = 2` (assigned when `assignSecond`),
an untagged `Nat`. -/
def mkGoals (assignSecond : Bool) : TermElabM (List MVarId) := do
  let g1 := (← mkFreshExprMVar (some (← parseTerm "1 = 1")) .syntheticOpaque `main).mvarId!
  let g2 := (← mkFreshExprMVar (some (mkConst ``True)) .syntheticOpaque).mvarId!
  let g3 := (← mkFreshExprMVar (some (← parseTerm "2 = 2")) .syntheticOpaque `h).mvarId!
  let g4 := (← mkFreshExprMVar (some (mkConst ``Nat)) .syntheticOpaque).mvarId!
  if assignSecond then g1.assign (← parseTerm "@rfl Nat 1")
  return [g1, g2, g3, g4]

def same (what : String) (run : Bool → TacticM String) (assignFirst : Bool) : TermElabM Bool := do
  let s ← saveState
  let go (port : Bool) : TermElabM String := do
    let gs ← mkGoals assignFirst
    let ctx : Tactic.Context := { elaborator := .anonymous }
    let (r, st) ← (do
        try run port catch e => pure s!"error {← e.toMessageData.toString}"
      ).run ctx |>.run { goals := gs }
    return s!"{r} | goals:{← showGoals st.goals} | all:{← showGoals gs}"
  let a ← go true
  s.restore
  let b ← go false
  s.restore
  if a == b then return true
  IO.println s!"{what} (first assigned: {assignFirst}):\n  port: {a}\n  lean: {b}"
  return false


def tests : TermElabM Bool := do
  let mut ok := true
  let tacs : List (String × (Bool → TacticM String)) := [
    ("getMainGoal", fun p => do
      let g ← if p then SleanTactic.getMainGoal else Tactic.getMainGoal
      return s!"{← g.getTag}"),
    ("popMainGoal", fun p => do
      let g ← if p then SleanTactic.popMainGoal else Tactic.popMainGoal
      return s!"{← g.getTag}"),
    ("getUnsolvedGoals", fun p => do
      let gs ← if p then SleanTactic.getUnsolvedGoals else Tactic.getUnsolvedGoals
      return s!"{← gs.mapM (·.getTag)}"),
    ("replaceMainGoal []", fun p => do
      if p then SleanTactic.replaceMainGoal [] else Tactic.replaceMainGoal []
      return ""),
    ("replaceMainGoal [last]", fun p => do
      let gs ← Tactic.getGoals
      if p then SleanTactic.replaceMainGoal [gs.getLast!] else Tactic.replaceMainGoal [gs.getLast!]
      return ""),
    ("pushGoals", fun p => do
      let gs ← Tactic.getGoals
      if p then SleanTactic.pushGoals gs.reverse else Tactic.pushGoals gs.reverse
      return ""),
    ("appendGoals", fun p => do
      let gs ← Tactic.getGoals
      if p then SleanTactic.appendGoals gs.reverse else Tactic.appendGoals gs.reverse
      return ""),
    ("getMainTag", fun p => do
      return s!"{← if p then SleanTactic.getMainTag else Tactic.getMainTag}"),
    ("getMainTarget", fun p => do
      return s!"{← ppExpr (← if p then SleanTactic.getMainTarget else Tactic.getMainTarget)}"),
    ("done", fun p => do
      if p then SleanTactic.done else Tactic.done
      return ""),
    ("focus", fun p => do
      let x : TacticM Unit := do Tactic.replaceMainGoal []
      if p then SleanTactic.focus x else Tactic.focus x
      return ""),
    ("focus fails", fun p => do
      let x : TacticM Unit := throwError "inner failure"
      if p then SleanTactic.focus x else Tactic.focus x
      return ""),
    ("focusAndDone", fun p => do
      let x : TacticM Unit := pure ()
      if p then SleanTactic.focusAndDone x else Tactic.focusAndDone x
      return ""),
    ("withMainContext", fun p => do
      let x : TacticM Unit := do logInfo m!"{(← getLCtx).getFVarIds.size}"
      if p then SleanTactic.withMainContext x else Tactic.withMainContext x
      return ""),
    ("tryTactic ok", fun p => do
      let x : TacticM Unit := Tactic.replaceMainGoal []
      return s!"{← if p then SleanTactic.tryTactic x else Tactic.tryTactic x}"),
    ("tryTactic fails", fun p => do
      let x : TacticM Unit := do Tactic.replaceMainGoal []; throwError "no"
      return s!"{← if p then SleanTactic.tryTactic x else Tactic.tryTactic x}"),
    ("tagUntaggedGoals", fun p => do
      let gs ← Tactic.getGoals
      if p then SleanTactic.tagUntaggedGoals `parent `case gs else Tactic.tagUntaggedGoals `parent `case gs
      return ""),
    ("tagUntaggedGoals one", fun p => do
      let gs ← Tactic.getGoals
      let gs := gs.filter fun g => g != gs[0]! && g != gs[2]! && g != gs[3]!
      if p then SleanTactic.tagUntaggedGoals `parent `case gs else Tactic.tagUntaggedGoals `parent `case gs
      return ""),
    ("tagUntaggedGoals duplicated", fun p => do
      let gs ← Tactic.getGoals
      let gs := gs ++ gs
      if p then SleanTactic.tagUntaggedGoals `parent `case gs else Tactic.tagUntaggedGoals `parent `case gs
      return ""),
    ("closeMainGoal", fun p => do
      let v ← parseTerm "@rfl Nat 1"
      if p then SleanTactic.closeMainGoal `tac v 1 else Tactic.closeMainGoal `tac v
      return ""),
    ("closeMainGoal mvar", fun p => do
      let v ← mkFreshExprMVar (← parseTerm "1 = 1")
      if p then SleanTactic.closeMainGoal `tac v 1 else Tactic.closeMainGoal `tac v
      return ""),
    ("closeMainGoal unchecked", fun p => do
      let v ← mkFreshExprMVar (← parseTerm "1 = 1")
      if p then SleanTactic.closeMainGoal `tac v 0 else Tactic.closeMainGoal `tac v (checkUnassigned := false)
      return ""),
    ("evalTacticAt", fun p => do
      let stx ← parseTactic "trivial"
      let g ← Tactic.getMainGoal
      let gs ← if p then SleanTactic.evalTacticAt stx g else Tactic.evalTacticAt stx g
      return s!"{← gs.mapM (·.getTag)}")]
  for (name, run) in tacs do
    for assignFirst in [false, true] do
      ok := (← same name run assignFirst) && ok
  -- Every goal solved: the error paths.
  for (name, run) in tacs.take 4 do
    ok := (← same s!"{name} (no goals)" (fun p => do Tactic.setGoals []; run p) false) && ok
  return ok

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- Notations such as `=` come from parser extensions, loaded with the initializers.
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let (ok, _) ← (MetaM.run' (Term.TermElabM.run' tests)).toIO
    { fileName := "<tactic-selftest>", fileMap := default } { env }
  IO.println (if ok then "ok" else "FAILED")
  return if ok then 0 else 1
