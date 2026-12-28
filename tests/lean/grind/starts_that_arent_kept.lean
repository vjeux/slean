import Lean
/-!
spec 027 FR75: `grind` goes on from where the last one with the same hypotheses stood, but not where a program's own code took part
in that. Each goal here has the hypotheses of the one before it, and code of the file's own runs while `grind` goes through them: it
counts the constants of the file, asks whether a theorem is there that the goal before it added, asks the machine something, throws,
or cancels the work. What it says at each goal is what it says in stock Lean. (slean-cli's `grind_starts` sees that slean takes none
of these over.)
-/
open Lean Meta Elab Command Tactic
set_option Elab.async false
set_option linter.all false
set_option pp.proofs true

/-- What Lean says of the command, how many names it took, and what it leaves. -/
elab "asked " t:command : command => do
  let before ← get
  let had := before.messages
  set { before with messages := {} }
  elabCommand t
  let after ← get
  let said ← after.messages.toList.mapM (·.data.toString)
  modify ({ · with messages := had })
  let made : Array (Name × ConstantInfo) := after.env.constants.map₂.foldl (init := #[]) fun all name c =>
    if before.env.contains name then all else all.push (name, c)
  IO.println s!"{after.ngen.idx - before.ngen.idx} names, {after.nextMacroScope - before.nextMacroScope} scopes: {said}"
  for (name, c) in made.qsort (·.1.lt ·.1) do
    let value := c.value? (allowOpaque := true)
    let says ← liftTermElabM <| value.mapM fun v => (Meta.ppExpr v : MetaM Format)
    IO.println s!"  {name} : {← liftTermElabM <| ppExpr c.type} :=\n    {says} {(c.type.hash, value.map (·.hash))}"

/-- `t` on the first goal, with `Meta`'s and `Core`'s caches empty, as they are after a declaration was added: slean keeps a start only
then, and only while a loop over goals has more to come (`all_goals`). What `t` doesn't close is closed by an axiom. -/
elab "one " t:tactic : tactic => do
  let g ← getMainGoal
  modifyThe Meta.State ({ · with cache := {} })
  modifyThe Core.State ({ · with cache := {} })
  let s ← saveState
  tryCatchRuntimeEx (do evalTactic t; done) fun ex => do
    s.restore
    logInfo m!"{← g.getTag}: {((← ex.toMessageData.toString).splitOn "\n").head!}"
    admitGoal g
macro "each " t:tactic : tactic => `(tactic| all_goals one $t)
/-- `t` on the first goal, in the context that `change` makes, with nothing of what it does left but how it ended. -/
def apart (t : Syntax) (change : Core.Context → Core.Context) : TacticM String := do
  let work : MetaM Unit := (discard <| Tactic.run (← getMainGoal) (evalTactic t)).run'
  let work : CoreM Unit := work.run' (← readThe Meta.Context) { ← getThe Meta.State with cache := {} }
  let state := { ← getThe Core.State with cache := {} }
  match ← (work.run (change (← readThe Core.Context)) state).toBaseIO with
  | .ok _ => return "came to its end"
  | .error ex => return s!"broke off: {ex.isInterrupt}, {ex.isMaxHeartbeat}, {ex.isMaxRecDepth}"

opaque probe : Nat → Nat
/-- How many constants there are whose name begins with `p`. -/
def countOf (p : Name) : CoreM Nat := do
  return (← getEnv).constants.map₂.foldl (fun n c _ => if p.isPrefixOf c then n + 1 else n) (0 : Nat)

section
/-- Goes through the constants. -/
local simproc [seval] countConstants (probe _) := fun e => do
  logInfo m!"{e}: {← countOf `T1} constants of T1's"
  return .continue
asked theorem T1 (p q r : Prop) (n : Nat) (h : probe n = 3) (a : p) (b : q) (c : r) : (p ∨ n = 1) ∧ (q ∨ n = 1) ∧ (r ∨ n = 1) := by
  refine ⟨?_, ?_, ?_⟩; each grind
end

section
/-- Asks for one name. -/
local simproc [seval] askName (probe _) := fun _ => do
  let env ← getEnv
  logInfo m!"{env.contains `T2._proof_1}, {env.contains `T2._proof_2}, {(env.find? `T2._proof_3).isSome}"
  return .continue
asked theorem T2 (p q r : Prop) (n : Nat) (h : probe n = 3) (a : p) (b : q) (c : r) : (p ∨ n = 2) ∧ (n = 2 ∨ q) ∧ (r ∨ n = 2) := by
  refine ⟨?_, ?_, ?_⟩; each grind
end

section
/-- Asks the machine something. -/
local simproc [seval] askMachine (probe _) := fun _ => do
  let n := (← IO.getEnv "HOME").isSome
  logInfo m!"asked the machine: {n}"
  return .continue
asked theorem T3 (p q r : Prop) (n : Nat) (h : probe n = 3) (a : p) (b : q) (c : r) : (p ∨ n = 3) ∧ (q ∨ n = 3) ∧ (r ∨ n = 3) := by
  refine ⟨?_, ?_, ?_⟩; each grind
end

section
/-- Throws from the second goal on. -/
local simproc [seval] throwLater (probe _) := fun _ => do
  let n ← countOf `T4
  if n = 0 then return .continue
  throwError "no more than one goal, and there are {n} constants"
asked theorem T4 (p q r : Prop) (n : Nat) (h : probe n = 3) (a : p) (b : q) (c : r) : (p ∨ n = 4) ∧ (q ∨ n = 4) ∧ (r ∨ n = 4) := by
  refine ⟨?_, ?_, ?_⟩; each grind
end

section
/-- Cancels the work that asks. -/
local simproc [seval] cancels (probe _) := fun _ => do
  if let some tk := (← readThe Core.Context).cancelTk? then tk.set
  return .continue
/-- `t` as work that can be cancelled, and then `u`. -/
elab "cancelled " t:tactic " then " u:tactic : tactic => do
  let tk ← IO.CancelToken.new
  logInfo (← apart t ({ · with cancelTk? := some tk }))
  evalTactic u
asked theorem T6 (p q r : Prop) (n : Nat) (h : probe n = 3) (a : p) (b : q) (c : r) : (p ∨ n = 6) ∧ (q ∨ n = 6) ∧ (r ∨ n = 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> cancelled grind then (clear h; each grind)
end

-- No code of the file's: the normalizer goes over what it gave metavariables of its own, in the order of their names' hashes.
section
variable {α : Type} [BEq α]
asked theorem T8 (a : α) (l : List α) (h : l.contains a = true ↔ ∃ b, b ∈ l ∧ (a == b) = true) (p q r : Prop)
    (hp : p) (hq : q) (hr : r) : (p ∨ a = a) ∧ (q ∨ l = l) ∧ r ∧ p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> each grind
end

open Grind in
/-- A solver of the file's own: what it sees of each term, and how many constants there are then. -/
def seesTerms : MetaM Unit := withImporting do
  let ext ← registerSolverExtension (σ := Nat) (return 0)
  ext.setMethods (internalize := fun e _ => do
    if e.isAppOf ``probe then
      ext.modifyState (· + 1)
      logInfo m!"solver: {e}, {← ext.getState} so far, {← countOf `T5} constants of T5's")
#eval seesTerms
asked theorem T5 (p q r : Prop) (n : Nat) (h : probe n = 3) (a : p) (b : q) (c : r) : (p ∨ n = 5) ∧ (q ∨ n = 5) ∧ (r ∨ n = 5) := by
  refine ⟨?_, ?_, ?_⟩; each grind
