import Lean
/-!
spec 023 FR46, FR47: how `TacticM` catches, restores and reads its context. Nine actions that succeed, fail, abort,
hit the recursion limit, catch inside, add info trees and traces, change the goals or assign them, under
- Lean's definitions as the compiler puts them into this file (`observing?`, `try … catch`, `Tactic.tryCatch`,
  `tryCatchRuntimeEx`, `<|>`, `saveState` with `restore`, `withoutRecover`),
- the library's own functions and instances, by `evalConst`,
- the tactics built on them, with the action as a tactic of this file.

Each line has the result or the exception, the messages, the goals and which are assigned, the traces and info trees
added, and what the action itself read (`recover`, `elaborator`), kept in the messages of the trace class `seen`.
-/
open Lean Meta Elab Tactic

def see (what : String) : TacticM Unit := do
  addTrace `seen m!"{what}: recover={(← read).recover} elaborator={(← read).elaborator}"

def actions : List (String × TacticM Unit) := [
  ("ok", do see "ok"; logInfo "ok ran"; setGoals []),
  ("error", do see "error"; logInfo "error ran"; throwError "boom"),
  ("abort", do see "abort"; logInfo "abort ran"; throwAbortTactic),
  ("runtime", do see "runtime"; logInfo "runtime ran"; throwMaxRecDepthAt .missing),
  ("inner catch", do
    see "inner"
    try throwError "inner boom" catch e => logInfo m!"inner caught: {e.toMessageData}"
    logInfo "after inner"),
  ("info and trace", do
    see "info"
    pushInfoLeaf (.ofCommandInfo { elaborator := `slean.info, stx := .missing })
    addTrace `slean.test m!"a trace"
    logInfo "info ran"),
  ("info, trace, then error", do
    pushInfoLeaf (.ofCommandInfo { elaborator := `slean.info, stx := .missing })
    addTrace `slean.test m!"a trace before the error"
    throwError "late boom"),
  ("goals", do let gs ← getGoals; setGoals (gs ++ gs)),
  ("assign then error", do
    (← getMainGoal).assign (mkConst ``True.intro)
    logInfo "assigned"
    throwError "after assigning")]

/-- Runs `p` and prints everything it changed or returned; then the state is as before. -/
def case (what : String) (p : TacticM String) : TacticM Unit := do
  let s ← Tactic.saveState
  let (traces0, infos0) := ((← getTraceState).traces.size, (← getInfoState).trees.size)
  let result ← tryCatchRuntimeEx (do pure s!"ok {← p}") fun e => do
    pure s!"exception {← e.toMessageData.toString}"
  let msgs ← (← Core.getMessageLog).toList.mapM fun m => m.data.toString
  let gs ← getGoals
  let goals ← gs.mapM fun g => do
    return s!"{← ppExpr (← instantiateMVars (← g.getType))}{if ← g.isAssigned then " (assigned)" else ""}"
  let traces ← ((← getTraceState).traces.toList.drop traces0).mapM fun t => t.msg.toString
  let infos := (← getInfoState).trees.size - infos0
  s.restore (restoreInfo := true)
  modifyTraceState fun t => { t with traces := {} }
  IO.println s!"{what}: {result}\n  messages {msgs}\n  goals {goals}, {infos} info trees\n  {traces}"

def handler (e : Exception) : TacticM Unit := do
  see "handler"
  logInfo m!"handler got: {e.toMessageData}"

def then' : TacticM Unit := do see "y"; logInfo "y ran"

def testTactic : Tactic := fun stx => do
  see "tactic"
  logInfo m!"tactic got: {stx}"
  if stx.isMissing then throwError "tactic failed on missing syntax"

unsafe def tests : TacticM Unit := do
  -- The library's functions themselves: a call by name is copied into this file.
  let fn (n : Name) : TacticM NonScalar := evalConst NonScalar n
  let tryCatch' : ∀ α : Type, TacticM α → (Exception → TacticM α) → TacticM α := unsafeCast (← fn ``Tactic.tryCatchRestore)
  let orElse' : ∀ α : Type, TacticM α → (Unit → TacticM α) → TacticM α := unsafeCast (← fn ``Tactic.orElse)
  let withoutRecover' : ∀ α : Type, TacticM α → TacticM α := unsafeCast (← fn ``Tactic.withoutRecover)
  let except : MonadExcept Exception TacticM := unsafeCast (← fn ``instMonadExceptExceptionTacticM)
  let backtrack : MonadBacktrack Tactic.SavedState TacticM := unsafeCast (← fn ``instMonadBacktrackSavedStateTacticM)
  for (name, x) in actions do
    case s!"observing? / {name}" do return toString (← observing? x).isSome
    case s!"try … catch / {name}" do
      try x catch e => handler e
      return ""
    case s!"Tactic.tryCatch / {name}" do Tactic.tryCatch x handler; return ""
    case s!"tryCatchRuntimeEx / {name}" do tryCatchRuntimeEx x handler; return ""
    case s!"<|> / {name}" do let _ ← (x <|> then' : TacticM Unit); return ""
    for ri in [true, false] do
      case s!"saveState/restore {ri} / {name}" do let s ← Tactic.saveState; x; s.restore ri; return ""
    case s!"withoutRecover / {name}" do Tactic.withoutRecover x; return ""
    case s!"withElaborator / {name}" do withReader ({ · with elaborator := `my.elab }) x; return ""
    case s!"the function tryCatchRestore / {name}" do tryCatch' Unit x handler; return ""
    case s!"the function orElse / {name}" do orElse' Unit x fun _ => then'; return ""
    case s!"the function withoutRecover / {name}" do withoutRecover' Unit x; return ""
    case s!"the instance MonadExcept / {name}" do
      except.tryCatch (do x; except.throw (.error .missing "thrown") : TacticM Unit) handler
      return ""
    case s!"the instance MonadBacktrack / {name}" do
      let s ← backtrack.saveState; x; backtrack.restoreState s
      return ""
  case "recover and elaborator" do return s!"{(← read).recover} {(← read).elaborator}"
  case "withoutRecover reads" do Tactic.withoutRecover (do see s!"{(← read).recover}"); return ""
  case "getGoals" do return toString (← getGoals).length
  case "setGoals" do let gs ← getGoals; setGoals (gs ++ gs.reverse); return ""
  case "modify goals (reverse)" do setGoals (← getGoals).reverse; return ""
  for stx in [Syntax.missing, mkAtom "tac"] do
    case s!"call a Tactic / {stx}" do testTactic stx; return ""

/-- `act n` runs action `n`. -/
elab "act" n:num : tactic => do
  let some (_, x) := actions[n.getNat]? | throwError "no such action"
  x
elab "y" : tactic => then'
/-- Fails from the second time on. -/
elab "once" : tactic => do
  if (← getTraceState).traces.toList.any fun t => t.msg matches .trace { cls := `once, .. } .. then throwError "again"
  addTrace `once "once"

def parseTactic (s : String) : TacticM Syntax := do
  match Parser.runParserCategory (← getEnv) `tactic s with
    | .ok stx => pure stx
    | .error e => throwError e

/-- Tactics around the action `@`. -/
def around : List String := [
  "@", "first | @ | y", "first | y | @", "first | fail | @", "try @", "(@) <|> y", "fail_if_success @", "any_goals @",
  "all_goals @", "@ <;> y", "y <;> @", "repeat (once; @)", "repeat' (once; @)", "repeat1' (once; @)", "iterate 2 @", "· @", "case a => @",
  "case' a => @", "next => @", "focus @", "(@; y)", "(y; @)", "(skip; @)", "(rotate_left; @)",
  "conv => skip", "induction 1 with | zero => @ | succ n => y", "cases 1 with | zero => @ | succ n => y",
  "cases 1 <;> @", "first | (@; fail) | y", "try (@; fail)", "first | (first | @ | y) | y", "set_option pp.all true in @",
  "with_reducible @", "open Nat in @", "unhygienic @", "(refine ?_; @)", "(constructor; @; y)", "and_intros <;> @"]

def mkGoals : MetaM (List MVarId) := do
  let t := mkConst ``True
  let a ← mkFreshExprMVar (some t) .syntheticOpaque (userName := `a)
  let b ← mkFreshExprMVar (some (mkAnd t t)) .syntheticOpaque (userName := `b)
  return [a.mvarId!, b.mvarId!]

def run (x : TacticM Unit) : TermElabM Unit := withEnableInfoTree true do
  let msgs ← Core.getMessageLog
  Core.resetMessageLog
  let gs ← mkGoals
  x.run { elaborator := `slean.selftest } |>.run' { goals := gs }
  Core.setMessageLog msgs

set_option maxHeartbeats 0

run_elab unsafe run tests

run_elab run do
  for t in around do
    let mut n := 0
    for (name, _) in actions do
      let t' := t.replace "@" s!"act {n}"
      n := n + 1
      case s!"`{t}` / {name}" do evalTactic (← parseTactic t'); return ""

/-! `try?` runs a tactic suggested to it through an evaluator of its own. (The suggestions for one goal run side by
side, so each goal here has one.) -/

elab "reads" : tactic => do
  IO.println s!"recover={(← read).recover} elaborator={(← read).elaborator}"
  (← getMainGoal).assign (← mkSorry (← getMainTarget) false)
macro "readsTwice" : tactic => `(tactic| (skip; reads))
@[try_tactic tacticReads] def evalReads : Tactic.Try.TryTactic := fun tac => do
  IO.println s!"try?'s own: elaborator={(← readThe Tactic.Context).elaborator}"
  evalTactic tac
  return tac
@[try_suggestion] def suggestReads (goal : MVarId) (_ : Try.Info) : MetaM (Array (TSyntax `tactic)) := do
  if (← goal.getType).isFVar then return #[← `(tactic| reads)]
  return #[← `(tactic| readsTwice)]

set_option Elab.async false in
example (p : Prop) : p := by try?
set_option Elab.async false in
example (p q : Prop) : p ∨ q := by try?
