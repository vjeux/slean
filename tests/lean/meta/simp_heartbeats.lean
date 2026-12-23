import Lean
/-! spec 001 FR5: `simp` counts no more heartbeats than stock Lean, and not so few that a call stock Lean stops
at a limit goes on for long. Each step of the engine charges for what Lean's makes in it
(`slean_meta_arena::beats`). When every step charged the same, a call whose rules apply nowhere counted up to
three times stock's number, and a proof with many of them ran out of `maxHeartbeats` in slean alone.

Each question is asked twice: under a tenth more than the allocations stock Lean v4.36.0 makes for it (the
number after its name), where it ends as without a limit, and under a tenth of them, where it runs out. -/
open Lean Meta Elab Command Term

def f (x : Nat) : Nat := x + 1
def g (x y : Nat) : Nat := x * y
theorem f_pos (x : Nat) (_ : 0 < x) : 0 < f x := Nat.succ_pos x

/-- How `x` ends when `limit` allocations may be made in it. -/
def under (limit : Nat) (x : TermElabM Bool) : TermElabM String := do
  let start ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
      return if ← x then "closed" else "open")
    fun ex => return if ex.isMaxHeartbeat then "timeout" else "error"

/-- `#ask name count n t with tac`: `tac` on the statement `t` put `n` times into its first variable, or on that
term being the variable. -/
elab "#ask " name:str count:num n:num t:term " with " tac:tactic : command => liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  lambdaTelescope (← instantiateMVars e) fun xs b => do
    let layer ← mkLambdaFVars #[xs[0]!] b
    let e := n.getNat.fold (fun _ _ e => layer.beta #[e]) xs[0]!
    let goal ← if (← inferType e).isProp then pure e else mkEq e xs[0]!
    let ask : TermElabM Bool := withoutModifyingState do
      modifyThe Meta.State fun s => { s with cache := {} }
      let m ← mkFreshExprMVar goal
      try discard <| Tactic.run m.mvarId! (Tactic.evalTactic tac); return true
      catch _ => return false
    -- The first time, instances are resolved and stay resolved.
    discard ask
    let n := count.getNat
    IO.println s!"{name.getString}: {← under (n + n / 10) ask}, {← under (n / 10) ask}"

set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
#ask "a sum, no rule applies" 22583 60 fun (x : Nat) => x + x with simp only [Nat.mul_zero]
#ask "a sum to the right, no rule applies" 22426 60 fun (y x : Nat) => x + y with simp only [Nat.mul_zero]
#ask "functions, no rule applies" 27983 60 fun (y x : Nat) => g x (f y) with simp only [Nat.mul_zero]
#ask "projections" 12889 60 fun (y x : Nat) => (y, x).1 with simp only [Nat.mul_zero]
#ask "projections, dsimp" 27810 60 fun (y x : Nat) => (y, x).1 with dsimp only
#ask "add_zero" 30047 40 fun (y : Nat) => y + 0 with simp only [Nat.add_zero]
#ask "and_true" 26905 40 fun (p : Prop) => p ∧ True with simp only [and_true]
#ask "exists" 79090 30 fun (p : Prop) => ∃ _ : Nat, p with simp
#ask "a sum, the default rules" 39764 30 fun (y x : Nat) => y + x * 1 with simp
#ask "a permutation" 488556 6 fun (y x z : Nat) => (y + x) + z with simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
#ask "a hypothesis that isn't found" 8974 25 fun (y : Nat) => f y with simp only [f_pos]
#ask "a list" 274614 20 fun (l : List Nat) => (l ++ [1]).map id with simp
#ask "ite" 10603 30 fun (y x : Nat) => if x = x then y else x with simp
