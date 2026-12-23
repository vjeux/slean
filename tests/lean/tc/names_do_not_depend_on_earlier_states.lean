import Lean
/-! spec 023 FR83, FR89: a type class question takes as many names in one Meta state whatever another
state asked before it on the same thread. An answer to a nested query that only the other state's cache
has is searched for again, as in Lean. Before, it was taken from what the thread still had of the other
state's questions, when this state's cache had the last of those by itself: how many names a
declaration took then depended on whether another thread had emptied that in between, so a file's
`.olean` differed from run to run on a loaded machine (Mathlib's
`Analysis.Distribution.SchwartzSpace.Basic`). -/
open Lean Meta

class Carrier (α : Type) where
  size : Nat

instance : Carrier Nat := ⟨3⟩

structure Vec (α : Type) (n : Nat) where
  x : Nat

/-! For `Mul (Vec Nat 4)`, unification needs `Carrier Nat` to see that its `size + 1` is 4. -/
instance [Carrier α] : Mul (Vec α (Carrier.size α + 1)) := ⟨fun a _ => a⟩
instance [Carrier α] : Add (Vec α (Carrier.size α + 1)) := ⟨fun a _ => a⟩

/-- Runs `x` in the Meta state `s` and the environment `env`: the state after it, and how many names it
took. -/
def takes (s : Meta.State) (env : Environment) (x : MetaM Unit) : MetaM (Meta.State × Nat) := do
  let (own, ownEnv) := (← getThe Meta.State, ← getEnv)
  setEnv env
  set s
  let before := (← getNGen).idx
  x
  let (after, taken) := (← getThe Meta.State, (← getNGen).idx - before)
  setEnv ownEnv
  set own
  return (after, taken)

run_meta do
  let env ← getEnv
  let new : Meta.State := { mctx := (← getMCtx) }
  let vec := mkApp2 (mkConst ``Vec) (mkConst ``Nat) (mkNatLit 4)
  let ask (cls : Name) (ty : Expr) : MetaM Unit := do
    let some _ ← synthInstance? (← mkAppM cls #[ty]) | throwError "no {cls}"
  let last := ask ``Inhabited (mkConst ``Bool)
  let (s, _) ← takes new env last
  let (_, alone) ← takes s env (ask ``Mul vec)
  let _ ← takes new env do
    ask ``Add vec
    last
  let (_, after) ← takes s env (ask ``Mul vec)
  logInfo m!"as many names alone as after another state's questions: {alone == after}"
