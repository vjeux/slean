import Lean
/-!
Differential test of slean's `TacticM` layer (crates/slean-tactic/src/runtime.rs, `TacticOps`)
against Lean's own combinators (Lean/Elab/Tactic/Basic.lean). Each `SleanTactic` declaration is a
Rust entry point (crates/slean-tactic/src/selftest.rs) running the action it is given through
`TacticOps`; its Lean counterpart runs the same action through Lean's definition. Both run from the
same state, on actions that succeed, fail with an error, abort, hit the recursion limit, catch
inside, add info trees and traces, change the goals and assign them. Results, exceptions,
messages, goals, assignments, trace and info-tree counts, and what the action itself saw
(`recover`, `elaborator`) must agree.

spec 023 FR46, FR47: catch flavours and restore rules, at the Rust layer.
-/
open Lean Meta Elab Tactic

namespace SleanTactic
@[extern "l_SleanTactic_observing"]
opaque observing (x : TacticM Unit) : TacticM (Option Unit) := pure none
@[extern "l_SleanTactic_tryCatchRestore"]
opaque tryCatchRestore (x : TacticM Unit) (h : Exception → TacticM Unit) : TacticM Unit := pure ()
@[extern "l_SleanTactic_tryCatch"]
opaque tryCatch (x : TacticM Unit) (h : Exception → TacticM Unit) : TacticM Unit := pure ()
@[extern "l_SleanTactic_tryCatchRuntime"]
opaque tryCatchRuntime (x : TacticM Unit) (h : Exception → TacticM Unit) : TacticM Unit := pure ()
@[extern "l_SleanTactic_orElse"]
opaque orElse (x y : TacticM Unit) : TacticM Unit := pure ()
@[extern "l_SleanTactic_saveRestore"]
opaque saveRestore (x : TacticM Unit) (restoreInfo : Nat) : TacticM Unit := pure ()
@[extern "l_SleanTactic_withoutRecover"]
opaque withoutRecover (x : TacticM Unit) : TacticM Unit := pure ()
@[extern "l_SleanTactic_withElaborator"]
opaque withElaborator (n : Name) (x : TacticM Unit) : TacticM Unit := pure ()
@[extern "l_SleanTactic_recover"]
opaque recover : TacticM Bool := pure false
@[extern "l_SleanTactic_elaborator"]
opaque elaborator : TacticM Name := pure .anonymous
@[extern "l_SleanTactic_getGoals"]
opaque getGoals : TacticM (List MVarId) := pure []
@[extern "l_SleanTactic_setGoals"]
opaque setGoals (gs : List MVarId) : TacticM Unit := pure ()
@[extern "l_SleanTactic_reverseGoals"]
opaque reverseGoals : TacticM Unit := pure ()
@[extern "l_SleanTactic_callTactic"]
opaque callTactic (f : Tactic) (stx : Syntax) : TacticM Unit := pure ()
end SleanTactic

/-- What an action saw, in order. -/
abbrev Seen := IO.Ref (Array String)

def see (r : Seen) (what : String) : TacticM Unit := do
  r.modify (·.push s!"{what}: recover={(← read).recover} elaborator={(← read).elaborator}")

/-- The actions the combinators run. -/
def actions (r : Seen) : List (String × TacticM Unit) := [
  ("ok", do see r "ok"; logInfo "ok ran"; Lean.Elab.Tactic.setGoals []),
  ("error", do see r "error"; logInfo "error ran"; throwError "boom"),
  ("abort", do see r "abort"; logInfo "abort ran"; throwAbortTactic),
  ("runtime", do see r "runtime"; logInfo "runtime ran"; throwMaxRecDepthAt .missing),
  ("inner catch", do
    see r "inner"
    try throwError "inner boom" catch e => logInfo m!"inner caught: {e.toMessageData}"
    logInfo "after inner"),
  ("info and trace", do
    see r "info"
    pushInfoLeaf (.ofCommandInfo { elaborator := `slean.info, stx := .missing })
    addTrace `slean.test m!"a trace"
    logInfo "info ran"),
  ("info, trace, then error", do
    pushInfoLeaf (.ofCommandInfo { elaborator := `slean.info, stx := .missing })
    addTrace `slean.test m!"a trace before the error"
    throwError "late boom"),
  ("goals", do
    let gs ← Lean.Elab.Tactic.getGoals
    Lean.Elab.Tactic.setGoals (gs ++ gs)),
  ("assign then error", do
    (← getMainGoal).assign (mkConst ``True.intro)
    logInfo "assigned"
    throwError "after assigning")]

structure Obs where
  result : String
  msgs : List String
  goals : List String
  assigned : List Bool
  traces : Nat
  infos : Nat
  seen : List String
  deriving BEq, Repr

/-- Runs `p` and records everything it changed or returned. Traces survive a restore, so only the
ones `p` adds count. -/
def observe (r : Seen) (p : TacticM String) : TacticM Obs := do
  r.set #[]
  let traces0 := (← getTraceState).traces.size
  let result ← tryCatchRuntimeEx (do pure s!"ok {← p}") fun e => do
    pure s!"exception {← e.toMessageData.toString}"
  let msgs ← (← Core.getMessageLog).toList.mapM fun m => m.data.toString
  let gs ← Lean.Elab.Tactic.getGoals
  let goals ← gs.mapM fun g => do return toString (← ppExpr (← instantiateMVars (← g.getType)))
  let assigned ← gs.mapM fun g => g.isAssigned
  return { result, msgs, goals, assigned, traces := (← getTraceState).traces.size - traces0,
           infos := (← getInfoState).trees.size, seen := (← r.get).toList }

/-- `port` and `lean` from the same state must give the same observations. -/
def same (r : Seen) (what : String) (port lean : TacticM String) : TacticM Bool := do
  let s ← Tactic.saveState
  let a ← observe r port
  s.restore (restoreInfo := true)
  let b ← observe r lean
  s.restore (restoreInfo := true)
  if a == b then return true
  IO.println s!"{what}:\n  port: {repr a}\n  lean: {repr b}"
  return false

def unitStr (_ : Unit) : String := "()"

def handler (r : Seen) (e : Exception) : TacticM Unit := do
  see r "handler"
  logInfo m!"handler got: {e.toMessageData}"

def testTactic (r : Seen) : Tactic := fun stx => do
  see r "tactic"
  logInfo m!"tactic got: {stx}"
  if stx.isMissing then throwError "tactic failed on missing syntax"

open SleanTactic in
def tests (r : Seen) : TacticM Bool := do
  let mut ok := true
  let y : TacticM Unit := do see r "y"; logInfo "y ran"
  for (name, x) in actions r do
    ok := (← same r s!"observing? / {name}"
      (do return toString (← SleanTactic.observing x).isSome)
      (do return toString (← observing? x).isSome)) && ok
    ok := (← same r s!"try … catch / {name}"
      (do SleanTactic.tryCatchRestore x (handler r); return "")
      (do
        try x catch e => handler r e
        return "")) && ok
    ok := (← same r s!"Tactic.tryCatch / {name}"
      (do SleanTactic.tryCatch x (handler r); return "")
      (do Tactic.tryCatch x (handler r); return "")) && ok
    ok := (← same r s!"tryCatchRuntimeEx / {name}"
      (do SleanTactic.tryCatchRuntime x (handler r); return "")
      (do tryCatchRuntimeEx x (handler r); return "")) && ok
    ok := (← same r s!"<|> / {name}"
      (do SleanTactic.orElse x y; return "")
      (do let _ ← (x <|> y : TacticM Unit); return "")) && ok
    for ri in [true, false] do
      ok := (← same r s!"saveState/restore {ri} / {name}"
        (do SleanTactic.saveRestore x (if ri then 1 else 0); return "")
        (do let s ← Tactic.saveState; x; s.restore ri; return "")) && ok
    ok := (← same r s!"withoutRecover / {name}"
      (do SleanTactic.withoutRecover x; return "")
      (do Tactic.withoutRecover x; return "")) && ok
    ok := (← same r s!"withElaborator / {name}"
      (do SleanTactic.withElaborator `my.elab x; return "")
      (do withReader ({ · with elaborator := `my.elab }) x; return "")) && ok
  ok := (← same r "recover and elaborator"
    (do return s!"{← SleanTactic.recover} {← SleanTactic.elaborator}")
    (do return s!"{(← read).recover} {(← read).elaborator}")) && ok
  ok := (← same r "withoutRecover reads"
    (do SleanTactic.withoutRecover (do let b ← SleanTactic.recover; see r s!"{b}"); return "")
    (do Tactic.withoutRecover (do let b := (← read).recover; see r s!"{b}"); return "")) && ok
  ok := (← same r "getGoals"
    (do return toString ((← SleanTactic.getGoals).map (·.name)))
    (do return toString ((← Lean.Elab.Tactic.getGoals).map (·.name)))) && ok
  ok := (← same r "setGoals"
    (do let gs ← Lean.Elab.Tactic.getGoals; SleanTactic.setGoals (gs ++ gs.reverse); return "")
    (do let gs ← Lean.Elab.Tactic.getGoals; Lean.Elab.Tactic.setGoals (gs ++ gs.reverse)
        return "")) && ok
  ok := (← same r "modify goals (reverse)"
    (do SleanTactic.reverseGoals; return "")
    (do Lean.Elab.Tactic.setGoals (← Lean.Elab.Tactic.getGoals).reverse; return "")) && ok
  for stx in [Syntax.missing, mkAtom "tac"] do
    ok := (← same r s!"call a Tactic / {stx}"
      (do SleanTactic.callTactic (testTactic r) stx; return "")
      (do testTactic r stx; return "")) && ok
  return ok

def mkGoals : MetaM (List MVarId) := do
  let t := mkConst ``True
  let a ← mkFreshExprMVar (some t) (userName := `a)
  let b ← mkFreshExprMVar (some (mkAnd t t)) (userName := `b)
  return [a.mvarId!, b.mvarId!]

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let r ← IO.mkRef #[]
  let run : MetaM Bool := Term.TermElabM.run' <| withEnableInfoTree true do
    let gs ← mkGoals
    let ok ← (tests r).run { elaborator := `slean.selftest } |>.run' { goals := gs }
    return ok
  let (ok, _) ← (MetaM.run' run).toIO { fileName := "<tactic-selftest>", fileMap := default }
    { env }
  IO.println (if ok then "ok" else "FAILED")
  return if ok then 0 else 1
