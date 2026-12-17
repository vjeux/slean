import Lean
open Lean Meta Elab Term Tactic

/-! spec 004 FR3 (meta-match batch 24): `asTask`/`asTask'` at `CoreM`, `MetaM`, `TermElabM` and
`TacticM`: the task's value, the state it ended in installed by the action the task holds (its
messages logged), the cancellation hook, and the task's exception rethrown. -/

#eval show CoreM Unit from do
  let t ← (do logInfo "from the core task"; return 1 : CoreM Nat).asTask'
  let v ← t.get
  IO.println s!"core: {v}"

#eval show CoreM Unit from do
  let (cancel, t) ← (do return 7 : CoreM Nat).asTask
  cancel
  IO.println s!"core after cancel: {← t.get}"

#eval show MetaM Unit from do
  let t ← (do
      logInfo "from the meta task"
      let m ← mkFreshExprMVar (mkConst ``Nat)
      return m.isMVar : MetaM Bool).asTask'
  let v ← t.get
  IO.println s!"meta: {v}"

#eval show MetaM Unit from do
  let t ← (throwError "the task failed" : MetaM Nat).asTask'
  try
    discard t.get
  catch e =>
    IO.println s!"caught: {← e.toMessageData.toString}"

#eval show TermElabM Unit from do
  let (_, t) ← (do logInfo "from the term task"; return 3 : TermElabM Nat).asTask
  IO.println s!"term: {← t.get}"

example : True := by
  run_tac do
    let t ← (do logInfo "from the tactic task"; return 4 : TacticM Nat).asTask'
    let v ← t.get
    logInfo m!"tactic: {v}"
  trivial
