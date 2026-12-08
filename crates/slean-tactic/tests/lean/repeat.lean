import Lean
-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
/-!
Differential test of the port of `Lean.Meta.Tactic.Repeat` (crates/slean-tactic/src/meta/tactic/
repeat.rs). `repeatCore`, `repeat` and `repeat1` are Rust entry points (crates/slean-tactic/src/
selftest.rs) running the port on the caller's dictionaries; the `Orig` ones call the
generic compiled symbols (`l_Lean_Meta_repeat_x27Core`, ..., through lean-calls): with `SLEAN_RUST=none`
they are Lean's compiled code, with the ports on they are the generated `export!` entries (which
also checks the entries' wiring). A direct call of `Lean.Meta.repeat'` would be specialized at
its call site, so only these reach the generic code, which takes the instance dictionaries. Both
run from the same state on the same goals, in `MetaM`, in `TacticM` and in a `StateT Nat MetaM`
with a user-defined backtracking instance, and must agree on the result, the exception, the
goals' final types and assignments and the number of calls of `f`.

spec 022 FR10: generic code through dictionaries.
-/
open Lean Meta Elab Tactic

namespace SleanTactic
@[extern "l_SleanTactic_repeatCore"]
opaque repeatCore {m : Type → Type} {ε σ : Type} [Monad m] [MonadExcept ε m]
    [MonadBacktrack σ m] [MonadMCtx m] (f : MVarId → m (List MVarId))
    (goals : List MVarId) (maxIters : Nat) : m (Bool × List MVarId) :=
  pure (false, [])
@[extern "l_SleanTactic_repeatCoreOrig"]
opaque repeatCoreOrig {m : Type → Type} {ε σ : Type} [Monad m] [MonadExcept ε m]
    [MonadBacktrack σ m] [MonadMCtx m] (f : MVarId → m (List MVarId))
    (goals : List MVarId) (maxIters : Nat) : m (Bool × List MVarId) :=
  pure (false, [])
@[extern "l_SleanTactic_repeat"]
opaque «repeat» {m : Type → Type} {ε σ : Type} [Monad m] [MonadExcept ε m]
    [MonadBacktrack σ m] [MonadMCtx m] (f : MVarId → m (List MVarId))
    (goals : List MVarId) (maxIters : Nat) : m (List MVarId) :=
  pure []
@[extern "l_SleanTactic_repeatOrig"]
opaque repeatOrig {m : Type → Type} {ε σ : Type} [Monad m] [MonadExcept ε m]
    [MonadBacktrack σ m] [MonadMCtx m] (f : MVarId → m (List MVarId))
    (goals : List MVarId) (maxIters : Nat) : m (List MVarId) :=
  pure []
@[extern "l_SleanTactic_repeat1"]
opaque repeat1 {m : Type → Type} {ε σ : Type} [Monad m] [MonadError m]
    [MonadExcept ε m] [MonadBacktrack σ m] [MonadMCtx m]
    (f : MVarId → m (List MVarId)) (goals : List MVarId) (maxIters : Nat) : m (List MVarId) :=
  pure []
@[extern "l_SleanTactic_repeat1Orig"]
opaque repeat1Orig {m : Type → Type} {ε σ : Type} [Monad m] [MonadError m]
    [MonadExcept ε m] [MonadBacktrack σ m] [MonadMCtx m]
    (f : MVarId → m (List MVarId)) (goals : List MVarId) (maxIters : Nat) : m (List MVarId) :=
  pure []
end SleanTactic

/-- Split conjunctions and close `True`; fails on anything else. -/
def splitStep (g : MVarId) : MetaM (List MVarId) := do
  let t ← whnfR (← g.getType)
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  else if t.isAppOfArity ``And 2 then
    g.apply (mkConst ``And.intro)
  else
    throwError "splitStep: not a conjunction: {t}"

/-- The counter is restored with the meta state. -/
instance : MonadBacktrack (Meta.SavedState × Nat) (StateT Nat MetaM) where
  saveState := do return (← liftM (m := MetaM) Meta.saveState, ← get)
  restoreState s := do liftM (m := MetaM) s.1.restore; set s.2

def tru := mkConst ``True
def fls := mkConst ``False
def eqn := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 1)

/-- Goal sets: conjunction trees with leaves `f` cannot close (`False`, `1 = 1`). -/
def goalSets : List (List Expr) := [
  [],
  [tru],
  [fls],
  [mkAnd tru tru],
  [mkAnd (mkAnd tru fls) (mkAnd eqn tru)],
  [mkAnd (mkAnd tru tru) (mkAnd tru tru), fls, mkAnd fls tru],
  [mkAnd (mkAnd (mkAnd tru fls) tru) (mkAnd (mkAnd eqn tru) (mkAnd tru (mkAnd fls fls)))]]

def showGoals (gs : List MVarId) : MetaM String := do
  return toString (← gs.mapM fun g => do return toString (← ppExpr (← g.getType)))

/-- Runs `run true` (the port) and `run false` (the original) on fresh goals of the same types
from the same state; their descriptions, exceptions and the goals' final values must agree. -/
def same (what : String) (types : List Expr) (run : Bool → List MVarId → MetaM String) :
    MetaM Bool := do
  let s ← saveState
  let go (port : Bool) : MetaM String := do
    let roots ← types.mapM fun t => return (← mkFreshExprMVar (some t)).mvarId!
    let r ← try run port roots catch e => pure s!"error {← e.toMessageData.toString}"
    let vals ← roots.mapM fun g => do return toString (← ppExpr (← instantiateMVars (mkMVar g)))
    return s!"{r} | {vals}"
  let a ← go true
  s.restore
  let b ← go false
  s.restore
  if a == b then return true
  IO.println s!"{what}:\n  port: {a}\n  orig: {b}"
  return false

open SleanTactic in
def tests : MetaM Bool := do
  let mut ok := true
  let f := splitStep
  -- StateT Nat MetaM: `g` counts its calls; failed calls are rolled back with the state.
  let g (x : MVarId) : StateT Nat MetaM (List MVarId) := do modify (· + 1); splitStep x
  for types in goalSets do
    for n in [0, 1, 2, 3, 5, 100000] do
      let w := s!"{types} maxIters {n}"
      ok := (← same s!"MetaM repeat'Core {w}" types fun port gs => do
        let (p, r) ← (if port then repeatCore f gs n else repeatCoreOrig f gs n)
        return s!"{p} {← showGoals r}") && ok
      ok := (← same s!"MetaM repeat' {w}" types fun port gs => do
        showGoals (← if port then «repeat» f gs n else repeatOrig f gs n)) && ok
      ok := (← same s!"MetaM repeat1' {w}" types fun port gs => do
        showGoals (← if port then repeat1 f gs n else repeat1Orig f gs n)) && ok
      ok := (← same s!"StateT repeat'Core {w}" types fun port gs => do
        let ((p, r), calls) ← (if port then repeatCore g gs n
          else repeatCoreOrig g gs n).run 0
        return s!"{p} {← showGoals r} calls {calls}") && ok
      ok := (← same s!"StateT repeat1' {w}" types fun port gs => do
        let (r, calls) ← (if port then repeat1 g gs n
          else repeat1Orig g gs n).run 0
        return s!"{← showGoals r} calls {calls}") && ok
      ok := (← same s!"TacticM repeat' {w}" types fun port gs => do
        let rest ← Term.TermElabM.run' do
          let mut rest := []
          for root in gs do
            rest := rest ++ (← Tactic.run root do
              let tf (x : MVarId) : TacticM (List MVarId) := liftMetaM (splitStep x)
              setGoals (← if port then «repeat» tf (← getGoals) n
                else repeatOrig tf (← getGoals) n))
          return rest
        showGoals rest) && ok
  -- A goal assigned behind repeat's back is skipped, not passed to `f`.
  ok := (← same "assigned goal skipped" [tru, tru] fun port gs => do
    let other := gs[1]!
    let h (x : MVarId) : StateT Nat MetaM (List MVarId) := do
      modify (· + 1)
      if !(← other.isAssigned) then other.assign (mkConst ``True.intro)
      splitStep x
    let (r, calls) ← (if port then «repeat» h gs 100000
      else repeatOrig h gs 100000).run 0
    return s!"{← showGoals r} calls {calls}") && ok
  return ok

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let (ok, _) ← (MetaM.run' tests).toIO { fileName := "<tactic-selftest>", fileMap := default } { env }
  IO.println (if ok then "ok" else "FAILED")
  return if ok then 0 else 1
