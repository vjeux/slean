import Lean
/-!
spec 027 FR81: a step of `grind`'s solver for associative operators takes as long when 100,000 constraints wait as when there are 1,000.
(One that counts those that wait takes the square: 9 seconds for 60,000 steps where Lean takes a tenth of one.)
-/
open Lean Meta Grind AC

axiom A : Type
axiom f : A → A → A
@[instance] axiom f_assoc : Std.Associative f

/-- How long `steps` steps take from 300 equations `z ∘ xᵢ ∘ z = xᵢ ∘ xᵢ₊₁`, of which every two have critical pairs, and how many
constraints wait then. -/
def took (steps : Nat) : MetaM (Nat × Nat) := do
  let (n, op) := (300, fun a b => mkApp2 (Lean.mkConst ``f) a b)
  let variables := (Array.range (n + 1)).map fun i => (Name.mkSimple s!"x{i}", fun _ => pure (Lean.mkConst ``A))
  withLocalDeclsD variables fun xs => do
  let equations ← (Array.range n).mapM fun i => mkEq (op xs[n]! (op xs[i]! xs[n]!)) (op xs[i]! xs[i + 1]!)
  withLocalDeclsD (equations.map fun e => (`h, fun _ => pure e)) fun _ => do
  let goal ← mkFreshExprMVar (Lean.mkConst ``False)
  let seen ← IO.mkRef (0, 0)
  -- (`grind` itself leaves the operators alone here: its own `check` would take the steps before)
  let params ← mkDefaultParams { ac := false, acSteps := steps, canonHeartbeats := 0 }
  discard <| GrindM.runAtGoal goal.mvarId! params fun goal => GoalM.run' goal do
    withTheReader Grind.Context (fun ctx => { ctx with config.ac := true }) do
      for e in (← get).exprs do AC.internalize e none
      for fact in (← get).facts do
        if let some (_, a, b) := fact.eq? then processNewEq a b
      let start ← IO.monoMsNow
      discard check
      let ms := (← IO.monoMsNow) - start
      seen.set (ms, (← AC.get').structs[0]!.queue.size)
  seen.get

run_meta do
  let (few, waiting) := (← took 10000, ← took 80000)
  -- (eight times the steps: eight times the time; the square would be 64. The 2 s are for a busy machine.)
  logInfo m!"{few.2} and {waiting.2} constraints wait"
  logInfo (if waiting.1 ≤ 20 * few.1 + 2000 then "it grows with the steps" else m!"{few.1} ms, then {waiting.1} ms")
