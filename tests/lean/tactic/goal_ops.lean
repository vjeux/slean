import Lean
/-!
spec 023 FR107: `Lean.Elab.Tactic.Basic`'s operations on the goal list, each called by its name on four goals (`main`, an
untagged one, `h`, an untagged one), with the first assigned or not, and with none: `getMainGoal`, `popMainGoal`,
`getUnsolvedGoals`, `replaceMainGoal`, `pushGoals`, `appendGoals`, `getMainTag`, `getMainTarget`, `done`, `focus`,
`focusAndDone`, `withMainContext`, `tryTactic`, `tagUntaggedGoals`, `closeMainGoal` and `evalTacticAt`. Then the tactics
written with them, on the same goals. Each line has the result or the error, the goal list afterwards with tags,
contexts and assignments, and the messages.
-/
open Lean Meta Elab Tactic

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

/-- Each goal's tag, whether it is assigned, and the goal. -/
def showGoals (gs : List MVarId) : MetaM String := do
  let mut out := ""
  for g in gs do
    let assigned ← g.isAssigned
    out := out ++ s!"\n  [{← g.getTag}{if assigned then " (assigned)" else ""}] {← ppGoal g}"
  return out

def mkGoals (assignFirst : Bool) : TermElabM (List MVarId) := do
  let g1 := (← mkFreshExprMVar (some (← parseTerm "1 = 1")) .syntheticOpaque `main).mvarId!
  let g2 := (← mkFreshExprMVar (some (mkConst ``True)) .syntheticOpaque).mvarId!
  let g3 := (← mkFreshExprMVar (some (← parseTerm "2 = 2")) .syntheticOpaque `h).mvarId!
  let g4 := (← mkFreshExprMVar (some (mkConst ``Nat)) .syntheticOpaque).mvarId!
  if assignFirst then g1.assign (← parseTerm "@rfl Nat 1")
  return [g1, g2, g3, g4]

def case (what : String) (assignFirst : Bool) (run : TacticM String) : TermElabM Unit := do
  let s ← saveState
  let msgs := (← Core.getMessageLog).toList.length
  let gs ← mkGoals assignFirst
  let ctx : Tactic.Context := { elaborator := .anonymous }
  let (r, st) ← (do try run catch e => pure s!"error {← e.toMessageData.toString}").run ctx |>.run { goals := gs }
  let new ← ((← Core.getMessageLog).toList.drop msgs).mapM fun m => m.data.toString
  let out := s!"{r} | goals:{← showGoals st.goals} | all:{← showGoals gs} | messages: {new}"
  s.restore
  IO.println s!"{what} (first assigned: {assignFirst}): {out}"

def ops : List (String × TacticM String) := [
  ("getMainGoal", do return s!"{← (← getMainGoal).getTag}"),
  ("popMainGoal", do return s!"{← (← popMainGoal).getTag}"),
  ("getUnsolvedGoals", do return s!"{← (← getUnsolvedGoals).mapM (·.getTag)}"),
  ("replaceMainGoal []", do replaceMainGoal []; return ""),
  ("replaceMainGoal [last]", do replaceMainGoal (← getGoals).getLast?.toList; return ""),
  ("pushGoals", do pushGoals (← getGoals).reverse; return ""),
  ("appendGoals", do appendGoals (← getGoals).reverse; return ""),
  ("getMainTag", do return s!"{← getMainTag}"),
  ("getMainTarget", do return s!"{← ppExpr (← getMainTarget)}"),
  ("done", do done; return ""),
  ("focus", do focus (replaceMainGoal []); return ""),
  ("focus fails", do focus (throwError "inner failure" : TacticM Unit); return ""),
  ("focusAndDone", do focusAndDone (pure ()); return ""),
  ("withMainContext", do withMainContext do logInfo m!"{(← getLCtx).getFVarIds.size}"
                         return ""),
  ("tryTactic ok", do return s!"{← tryTactic (replaceMainGoal [])}"),
  ("tryTactic fails", do return s!"{← tryTactic (do replaceMainGoal []; throwError "no" : TacticM Unit)}"),
  ("tagUntaggedGoals", do tagUntaggedGoals `parent `case (← getGoals); return ""),
  ("tagUntaggedGoals one", do
    let gs ← getGoals
    tagUntaggedGoals `parent `case (gs.filter fun g => g != gs[0]! && g != gs[2]! && g != gs[3]!)
    return ""),
  ("tagUntaggedGoals duplicated", do let gs ← getGoals; tagUntaggedGoals `parent `case (gs ++ gs); return ""),
  ("closeMainGoal", do closeMainGoal `tac (← parseTerm "@rfl Nat 1"); return ""),
  ("closeMainGoal mvar", do closeMainGoal `tac (← mkFreshExprMVar (← parseTerm "1 = 1")); return ""),
  ("closeMainGoal unchecked", do
    closeMainGoal `tac (← mkFreshExprMVar (← parseTerm "1 = 1")) (checkUnassigned := false)
    return ""),
  ("evalTacticAt", do return s!"{← (← evalTacticAt (← parseTactic "trivial") (← getMainGoal)).mapM (·.getTag)}")]

run_elab
  for (name, run) in ops do
    for assignFirst in [false, true] do case name assignFirst run
  for (name, run) in ops do case s!"{name}, no goals" false do setGoals []; run

/-! The tactics written with them. -/

/-- Adds the main goal's tag and the number of goals to the messages. -/
elab "look" : tactic => do 
  let tag ← try getMainTag catch _ => pure `none
  logInfo m!"{tag}, {(← getUnsolvedGoals).length} goals"
/-- Doubles the goal list. -/
elab "double" : tactic => do setGoals ((← getGoals) ++ (← getGoals))

def tactics : List String := [
  "focus trivial", "focus skip", "focus fail", "· trivial", "· skip", "· fail", "(trivial; trivial)", "done",
  "case h => rfl", "case main => skip", "case nope => rfl", "case' h => look", "next => rfl", "next => skip",
  "case h | main => rfl", "rotate_left", "rotate_right 3", "rotate_left 5", "case' main h => skip", "all_goals (first | rfl | skip)",
  "all_goals trivial", "all_goals look", "any_goals rfl", "any_goals fail", "trivial <;> look",
  "double <;> look", "constructor <;> look", "exact rfl", "exact ?_", "exact ?x", "refine ?a", "refine ⟨⟩",
  "apply Eq.symm", "apply Eq.trans", "show 1 = 1", "show 2 = 2", "change 0 + 1 = 1", "calc 1 = 1 := rfl",
  "calc 1 = 1 := ?s", "rw [← Nat.add_zero 1]", "simpa", "exact fun h => h", "iterate 3 trivial", "repeat trivial",
  "repeat' trivial", "repeat1' trivial", "repeat1' fail", "sleep 0", "stop trivial", "admit", "exfalso", "clear h",
  "induction 1 with | zero => look; rfl | succ n ih => look; rfl", "cases 1 with | zero => rfl | succ n => look; rfl",
  "induction 1 with (try rfl) | succ n ih => look", "induction 1 with look | zero => rfl | succ n ih => rfl",
  "cases 1 with fail | zero => rfl", "cases 1 with double | zero => look | succ n => look", "cases 1 with | zero => rfl", "cases 1 <;> look", "rcases (1 : Nat) with _ | n", "match 1 with | 0 => rfl | n + 1 => rfl",
  "first | fail | rfl", "first | fail | look", "try fail", "fail_if_success rfl", "fail_if_success fail",
  "infer_instance", "decide", "omega", "assumption", "intro x", "and_intros", "conv => lhs", "conv => rfl"]

set_option maxHeartbeats 0

run_elab
  for t in tactics do
    for assignFirst in [false, true] do
      case s!"`{t}`" assignFirst do Tactic.run (← getMainGoal) (evalTactic (← parseTactic t)) |> discard; return ""
      case s!"`{t}` on all" assignFirst do evalTactic (← parseTactic t); return ""
