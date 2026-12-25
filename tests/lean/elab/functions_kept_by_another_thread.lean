import Lean
/-! spec 003 FR13: what a function of Lean's returns can be kept by whoever calls it: in a global reference, or by another thread. Those here
return functions, or values with functions in them, and slean writes these in Rust: each has to hold its Lean values where a thread that gets
it finds them. (Until Dec 25, 2026 the context of a `simp` with a discharger ended the process.) Everything prints what stock Lean prints. -/

open Lean Meta Elab Tactic

/-- `a` through the memory of another thread, and back. -/
def elsewhere (a : α) : IO α := do
  let r ← IO.mkRef (some a)
  let t ← IO.asTask (prio := .dedicated) do
    let some a ← r.get | throw (IO.userError "it's gone")
    r.set (some a)
    return some a
  let some a ← IO.ofExcept t.get | throw (IO.userError "it's gone")
  return a

/-! ## The context of a `simp` with a discharger -/

elab "share_simp_context" : tactic => do
  let r ← mkSimpContext (← `(tactic| simp (disch := omega) only [Nat.sub_add_cancel])) (eraseLocal := false)
  let ref ← IO.mkRef (some r)
  let task ← IO.asTask (return (← ref.get).isSome)
  logInfo m!"{← IO.ofExcept task.get}"

example : True := by
  share_simp_context
  trivial

elab "simp_elsewhere " s:tactic : tactic => withMainContext do
  let r ← mkSimpContext s (eraseLocal := false)
  let ctx ← elsewhere r.ctx
  let procs ← elsewhere r.simprocs
  let d ← elsewhere r.dischargeWrapper
  let _ ← d.with fun discharge? => simpLocation ctx procs discharge? (expandOptLocation s.raw[5])

example (a b : Nat) (h : b ≤ a) : a - b + b = a := by
  simp_elsewhere simp (disch := omega) only [Nat.sub_add_cancel]
example (a b : Nat) (h : b < a) : a - b + b = a := by
  simp_elsewhere simp (disch := exact Nat.le_of_lt (by assumption)) only [Nat.sub_add_cancel]
example (a b : Nat) : a - b + b = a := by
  simp_elsewhere simp (disch := omega) only [Nat.sub_add_cancel]
example (p : Prop) (h : p ∧ True) : p := by
  simp_elsewhere simp at h
  exact h

/-! ## One context for calls on several threads at a time -/

elab "simp_twice" : tactic => withMainContext do
  let r ← mkSimpContext (← `(tactic| simp (disch := omega) only [Nat.sub_add_cancel])) (eraseLocal := false)
  let g ← getMainGoal
  let act : TacticM String := do
    setGoals [g]
    let _ ← r.dischargeWrapper.with fun d => simpLocation r.ctx r.simprocs d (.targets #[] true)
    return s!"{(← getUnsolvedGoals).length} goals left"
  for said in ← TacticM.par [act, act, act] do
    match said with
    | .ok (s, _) => logInfo s
    | .error e => logInfo e.toMessageData
  let _ ← act

example (a b : Nat) (h : b ≤ a) : a - b + b = a := by simp_twice

/-! ## A tactic's info, made later -/

elab "info_elsewhere" : tactic => withMainContext do
  let later ← elsewhere (← mkInitialTacticInfo (← getRef))
  evalTactic (← `(tactic| exact rfl))
  let .ofTacticInfo i ← later | return
  logInfo m!"{i.goalsBefore.length} goals before, {i.goalsAfter.length} after"

example : 1 = 1 ∧ 2 = 2 := by
  constructor
  info_elsewhere
  info_elsewhere

/-! ## An action for any monad with an environment -/

run_meta do
  let env ← getEnv
  let act : MetaM Unit ← elsewhere (setEnv (env.setMainModule `Another))
  act
  logInfo m!"{(← getEnv).mainModule}"
  setEnv env
