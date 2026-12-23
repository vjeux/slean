import Lean
/-!
spec 023 FR50: `Lean.Meta.Tactic.Repeat`'s `repeat'Core`, `repeat'` and `repeat1'` over the caller's instances. The
compiler copies them where they are called, for the caller's monad; `evalConst` gives the functions themselves, which
take the instances as arguments. Both ways, in `MetaM`, in `TacticM` and in a `StateT Nat MetaM` with a backtracking
instance of the file's own, on conjunction trees some of whose leaves cannot be closed, with several bounds. Then the
tactics `repeat'` and `repeat1'`. Each line has the result or the error, the goals left, the values of the goals
given and how often the function was called.
-/
open Lean Meta Elab Tactic

/-- Apart from the application around it: up to v4.35.0 stock Lean's interpreter ends the process where it applies a
closure to more than 16 arguments at once. -/
@[noinline] def apart (x : α) : α := x

/-- The types of the three functions. -/
abbrev Core := ∀ (m : Type → Type) (ε σ : Type), Monad m → MonadExcept ε m → MonadBacktrack σ m → MonadMCtx m →
  (MVarId → m (List MVarId)) → List MVarId → Nat → m (Bool × List MVarId)
abbrev Rep := ∀ (m : Type → Type) (ε σ : Type), Monad m → MonadExcept ε m → MonadBacktrack σ m → MonadMCtx m →
  (MVarId → m (List MVarId)) → List MVarId → Nat → m (List MVarId)
abbrev Rep1 := ∀ (m : Type → Type) (ε σ : Type), Monad m → MonadError m → MonadExcept ε m → MonadBacktrack σ m →
  MonadMCtx m → (MVarId → m (List MVarId)) → List MVarId → Nat → m (List MVarId)

/-- Splits conjunctions and closes `True`; fails on anything else. -/
def splitStep (g : MVarId) : MetaM (List MVarId) := do
  let t ← whnfR (← g.getType)
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  else if t.isAppOfArity ``And 2 then
    g.apply (mkConst ``And.intro)
  else
    throwError "splitStep: not a conjunction: {t}"

/-- The counter is restored with the state. -/
instance : MonadBacktrack (Meta.SavedState × Nat) (StateT Nat MetaM) where
  saveState := do return (← liftM (m := MetaM) Meta.saveState, ← get)
  restoreState s := do liftM (m := MetaM) s.1.restore; set s.2

def tru := mkConst ``True
def fls := mkConst ``False
def eqn := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 1)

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

def case (what : String) (types : List Expr) (run : List MVarId → MetaM String) : MetaM Unit := do
  let s ← saveState
  let roots ← types.mapM fun t => return (← mkFreshExprMVar (some t)).mvarId!
  let r ← try run roots catch e => pure s!"error {← e.toMessageData.toString}"
  let vals ← roots.mapM fun g => do return toString (← ppExpr (← instantiateMVars (mkMVar g)))
  s.restore
  IO.println s!"{what}: {r} | {vals}"

/-- `StateT Nat MetaM`'s step counts its calls; a failed call's count is rolled back with the state. -/
def counted (x : MVarId) : StateT Nat MetaM (List MVarId) := do modify (· + 1); splitStep x

def tests (how : String) (core : Core) (rep : Rep) (rep1 : Rep1) : MetaM Unit := do
  for types in goalSets do
    for n in [0, 1, 2, 3, 5, 100000] do
      let w := s!"{how} {types} maxIters {n}"
      case s!"MetaM repeat'Core {w}" types fun gs => do
        let (p, r) ← core MetaM Exception Meta.SavedState inferInstance inferInstance inferInstance inferInstance splitStep gs n
        return s!"{p} {← showGoals r}"
      case s!"MetaM repeat' {w}" types fun gs => do
        showGoals (← rep MetaM Exception Meta.SavedState inferInstance inferInstance inferInstance inferInstance splitStep gs n)
      case s!"MetaM repeat1' {w}" types fun gs => do
        showGoals (← rep1 MetaM Exception Meta.SavedState inferInstance inferInstance inferInstance inferInstance inferInstance
          splitStep gs n)
      case s!"StateT repeat'Core {w}" types fun gs => do
        let ((p, r), calls) ← (core (StateT Nat MetaM) Exception (Meta.SavedState × Nat) inferInstance inferInstance
          inferInstance inferInstance counted gs n).run 0
        return s!"{p} {← showGoals r} calls {calls}"
      case s!"StateT repeat1' {w}" types fun gs => do
        let (r, calls) ← (apart (rep1 (StateT Nat MetaM) Exception (Meta.SavedState × Nat) inferInstance inferInstance inferInstance
          inferInstance inferInstance counted gs n)).run 0
        return s!"{← showGoals r} calls {calls}"
      case s!"TacticM repeat' {w}" types fun gs => do
        showGoals (← Term.TermElabM.run' do
          let mut rest := []
          for root in gs do
            rest := rest ++ (← Tactic.run root do
              setGoals (← apart (rep TacticM Exception Tactic.SavedState inferInstance inferInstance inferInstance inferInstance
                (fun x => liftMetaM (splitStep x)) (← getGoals) n)))
          return rest)
  -- A goal assigned behind `repeat'`'s back is skipped, not passed to the function.
  case s!"{how} assigned goal skipped" [tru, tru] fun gs => do
    let other := gs[1]!
    let step (x : MVarId) : StateT Nat MetaM (List MVarId) := do
      modify (· + 1)
      if !(← other.isAssigned) then other.assign (mkConst ``True.intro)
      splitStep x
    let (r, calls) ← (rep (StateT Nat MetaM) Exception (Meta.SavedState × Nat) inferInstance inferInstance inferInstance
      inferInstance step gs 100000).run 0
    return s!"{← showGoals r} calls {calls}"

set_option maxHeartbeats 0

/-! The functions themselves. -/
unsafe def theFunctions : MetaM Unit := do
  let core ← evalConst NonScalar ``Lean.Meta.repeat'Core
  let rep ← evalConst NonScalar ``Lean.Meta.repeat'
  let rep1 ← evalConst NonScalar ``Lean.Meta.repeat1'
  tests "the function" (unsafeCast core) (unsafeCast rep) (unsafeCast rep1)

run_meta unsafe theFunctions

/-! The compiler's copies. -/
run_meta
  tests "copied" (fun _ _ _ _ _ _ _ f gs n => Lean.Meta.repeat'Core f gs n)
    (fun _ _ _ _ _ _ _ f gs n => Lean.Meta.repeat' f gs n) (fun _ _ _ _ _ _ _ _ f gs n => Lean.Meta.repeat1' f gs n)

/-! The tactics. -/
example : (True ∧ True) ∧ (True ∧ True) := by repeat' constructor
example : (True ∧ False) ∧ (True ∧ True) := by repeat' constructor
example : (True ∧ False) ∧ (True ∧ True) := by repeat1' constructor
example : False := by repeat1' constructor
example : False := by repeat' constructor
example (p q : Prop) (hp : p) : (p ∧ q) ∧ (q ∧ p) := by repeat' first | assumption | constructor
example (p q : Prop) (hp : p) : (p ∧ q) ∧ (q ∧ p) := by repeat1' first | assumption | constructor
example : True ∧ True := by constructor; repeat1' trivial; all_goals trivial
