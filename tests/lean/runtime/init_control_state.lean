import Lean
open Lean

/-!
spec 002 FR29: `Init.Control.State`'s compiled code is slean-init's Rust. Lean's compiler inlines
these instances and `@[inline]` functions at every use site, so each one is taken here as a value
(`evalConst`), applied, and used through generic code that cannot be specialized at it: the calls
reach the compiled lambdas. Covered: `StateT.instMonad` (every field: `StateT.pure`, `bind`, `map`
and the derived ones), `instAlternative` (`StateT.failure`, `orElse`), `instMonadLift`
(`StateT.lift`), `instMonadFunctor`, `instMonadExceptOf`, `instMonadStateOfStateTOfMonad`
(`StateT.get`, `set`, `modifyGet`), `StateT.monadControl`, `StateT.tryFinally`,
`instMonadAttachStateTOfMonad`, `ForM.forIn`, and `StateT.run`/`run'`/`mk`. Everything prints what
reference Lean prints.
-/

/-- Every field of `Monad m`, through the instance argument. -/
def script {m : Type → Type} [Monad m] (k : Nat → m Nat) : m (List Nat) := do
  let a ← k 3
  let b ← (· * 2) <$> k a
  let c ← Functor.mapConst 42 (k 1)
  let d ← (fun (p q : Nat) => p * q) <$> k a <*> k 2
  let e ← k b <* k 0
  let g ← k 1 *> k c
  return [a, b, c, d, e, g]

/-- `get`, `set` and `modifyGet`, through the instance arguments. -/
def states {m : Type → Type} [Monad m] [MonadStateOf Nat m] : m (List Nat) := do
  let a ← getThe Nat
  set (a + 10)
  let b ← modifyGetThe Nat fun s => (s * 2, s + 1)
  let c ← getThe Nat
  return [a, b, c]

/-- `failure` and `<|>`, through the instance arguments. -/
def alts {m : Type → Type} [Monad m] [Alternative m] (k : Nat → m Nat) : m (List Nat) := do
  let a ← (failure <|> k 5)
  let b ← (k 7 <|> failure)
  let c ← (k 50 <|> k 2)
  return [a, b, c]

/-- `throw` and `tryCatch` of `MonadExceptOf ε m`, through the instance argument. -/
def excepts {ε : Type} {m : Type → Type} [Monad m] [MonadExceptOf ε m] (e : ε) (k : Nat → m Nat) :
    m (List Nat) := do
  let a ← tryCatchThe ε (k 1) (fun _ => k 100)
  let b ← tryCatchThe ε (throwThe ε e) (fun _ => k 4)
  let c ← tryCatchThe ε (k 60) (fun _ => k 6)
  return [a, b, c]

/-- A `StateT Nat Id` step: adds `n` to the state, returns the old state plus `n`. -/
def step (n : Nat) : StateT Nat Id Nat := fun s => (s + n, s + n)

unsafe def compiled (n : Name) : CoreM NonScalar := evalConst NonScalar n

unsafe def checkAll : CoreM Unit := do
  let base : Monad Id := inferInstance
  -- `StateT.instMonad`
  let mkMonad : Unit → Unit → Monad Id → Monad (StateT Nat Id) :=
    unsafeCast (← compiled ``StateT.instMonad)
  let inst := mkMonad () () base
  IO.println (repr ((@script (StateT Nat Id) inst step).run 0))
  IO.println (repr ((@script (StateT Nat Id) inst step).run 100))
  -- `instMonadStateOfStateTOfMonad`
  let mkState : Unit → Unit → Monad Id → MonadStateOf Nat (StateT Nat Id) :=
    unsafeCast (← compiled ``instMonadStateOfStateTOfMonad)
  IO.println (repr ((@states (StateT Nat Id) inst (mkState () () base)).run 5))
  -- `StateT.instAlternative` over `Option`
  let optMonad : Monad (Option : Type → Type) := inferInstance
  let optAlt : Alternative (Option : Type → Type) := inferInstance
  let mkAlt : Unit → Unit → Monad (Option : Type → Type) → Alternative (Option : Type → Type) →
      Alternative (StateT Nat Option) :=
    unsafeCast (← compiled ``StateT.instAlternative)
  let instO : Monad (StateT Nat Option) := unsafeCast (mkMonad () () (unsafeCast optMonad))
  let stepO (n : Nat) : StateT Nat Option Nat := fun s => if n > 10 then none else some (n + s, s + 1)
  IO.println (repr ((@alts (StateT Nat Option) instO (mkAlt () () optMonad optAlt) stepO).run 0))
  IO.println (repr ((@alts (StateT Nat Option) instO (mkAlt () () optMonad optAlt)
    (fun n => if n == 5 then stepO 50 else stepO n)).run 0))
  -- `StateT.instMonadLift` and `StateT.instMonadFunctor`
  let mkLift : Unit → Unit → Monad Id → MonadLift Id (StateT Nat Id) :=
    unsafeCast (← compiled ``StateT.instMonadLift)
  IO.println (repr ((@MonadLift.monadLift _ _ (mkLift () () base) Nat (8 : Id Nat)).run 3))
  let mkFunctor : Unit → Unit → MonadFunctor (StateM Nat) (StateT String (StateM Nat)) :=
    unsafeCast (← compiled ``StateT.instMonadFunctor)
  let mapped := @MonadFunctor.monadMap _ _ (mkFunctor () ()) Nat
    (fun {β} (x : StateM Nat β) => do modify (· + 100); x)
    (fun (s : String) => (pure (s.length, s ++ "!") : StateM Nat (Nat × String)))
  IO.println (repr ((mapped.run "ab").run 1))
  -- `StateT.instMonadExceptOf` over `Except String`
  let exBase : MonadExceptOf String (Except String : Type → Type) := inferInstance
  let exMonad : Monad (Except String : Type → Type) := inferInstance
  let mkEx : Unit → Unit → Monad (Except String : Type → Type) → Unit →
      MonadExceptOf String (Except String : Type → Type) →
      MonadExceptOf String (StateT Nat (Except String)) :=
    unsafeCast (← compiled ``StateT.instMonadExceptOf)
  let instE : Monad (StateT Nat (Except String)) := unsafeCast (mkMonad () () (unsafeCast exMonad))
  let stepE (n : Nat) : StateT Nat (Except String) Nat :=
    fun s => if n > 50 then .error s!"big {n} at {s}" else .ok (n + s, s + 1)
  IO.println (repr ((@excepts String (StateT Nat (Except String)) instE (mkEx () () exMonad () exBase)
    "boom" stepE).run 0))
  -- `StateT.monadControl`: `liftWith` and `restoreM`
  let mkControl : Unit → Unit → Monad Id → MonadControl Id (StateT Nat Id) :=
    unsafeCast (← compiled ``StateT.monadControl)
  let control := mkControl () () base
  let lifted : StateT Nat Id (Nat × Nat) := @MonadControl.liftWith Id (StateT Nat Id) control _
    (fun runInBase => (unsafeCast (runInBase (step 4)) : Id (Nat × Nat)))
  IO.println (repr (lifted.run 10))
  let restored : StateT Nat Id Nat := @MonadControl.restoreM Id (StateT Nat Id) control Nat
    (unsafeCast (pure (9, 77) : Id (Nat × Nat)))
  IO.println (repr (restored.run 10))
  -- `StateT.tryFinally` over `Id`
  let finBase : MonadFinally (Id : Type → Type) := inferInstance
  let mkFinally : Unit → Unit → MonadFinally (Id : Type → Type) → Monad Id →
      MonadFinally (StateT Nat Id) :=
    unsafeCast (← compiled ``StateT.tryFinally)
  let fin := mkFinally () () finBase base
  let r := @MonadFinally.tryFinally' (StateT Nat Id) fin Nat Nat (step 3)
    (fun a? => fun s => ((match a? with | some a => a * 1000 | none => 1) + s, s + 7))
  IO.println (repr (r.run 1))
  -- `instMonadAttachStateTOfMonad` over `Id`
  let attachBase : MonadAttach (Id : Type → Type) := inferInstance
  let mkAttach : Unit → Unit → Monad Id → MonadAttach (Id : Type → Type) →
      MonadAttach (StateT Nat Id) :=
    unsafeCast (← compiled ``instMonadAttachStateTOfMonad)
  let attached := @MonadAttach.attach (StateT Nat Id) (mkAttach () () base attachBase) Nat (step 6)
  IO.println (repr ((attached.run 2).map (·.1) id))
  -- `ForM.forIn` over a list, with an early `done`
  let forIn : Unit → Unit → Unit → Unit → Monad Id →
      ForM (StateT Nat (ExceptT Nat Id)) (List Nat) Nat → List Nat → Nat →
      (Nat → Nat → Id (ForInStep Nat)) → Id Nat :=
    unsafeCast (← compiled ``ForM.forIn)
  let forM' : ForM (StateT Nat (ExceptT Nat Id)) (List Nat) Nat := inferInstance
  IO.println (forIn () () () () base forM' [1, 2, 3, 4] 0 (fun a b => .yield (a + b)))
  IO.println (forIn () () () () base forM' [1, 2, 30, 4] 0
    (fun a b => if a > 10 then .done (b + 1000) else .yield (a + b)))
  -- `StateT.run'`, `StateT.run` and `StateT.mk` as values
  let run2 : Unit → Unit → Functor Id → Unit → StateT Nat Id Nat → Nat → Id Nat :=
    unsafeCast (← compiled ``StateT.run')
  IO.println (run2 () () inferInstance () (step 5) 1)
  let run : Unit → Unit → Unit → StateT Nat Id Nat → Nat → Id (Nat × Nat) :=
    unsafeCast (← compiled ``StateT.run)
  IO.println (repr (run () () () (step 5) 2))
  let mk : Unit → Unit → Unit → (Nat → Id (Nat × Nat)) → Nat → Id (Nat × Nat) :=
    unsafeCast (← compiled ``StateT.mk)
  IO.println (repr (mk () () () (fun s => (s, s * 3)) 4))

#eval checkAll
