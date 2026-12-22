import Lean
open Lean

/-!
spec 002 FR29: `Init.Control.Option`'s compiled code is slean-init's Rust. Lean's compiler inlines
these instances and `@[inline]` functions at every use site, so each one is taken here as a value
(`evalConst`), applied, and used through generic code that cannot be specialized at it: the calls
reach the compiled lambdas. Covered: `OptionT.instMonad` (every field), `instAlternative`,
`instMonadLift`, `instMonadFunctor`, `instMonadExceptOfPUnit`, `instMonadExceptOf`,
`instMonadAttach`, `instMonadControlOptionTOfMonad`, `instInhabitedOfPure`, `instToBoolOption`,
and `OptionT.run`/`mk`. Everything prints what reference Lean prints.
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

/-- A value of `OptionT Id Nat`: `none` past `lim`, else `some (n + 1)`. -/
def step (lim n : Nat) : OptionT Id Nat :=
  OptionT.mk (m := Id) (if n > lim then none else some (n + 1))

unsafe def compiled (n : Name) : CoreM NonScalar := evalConst NonScalar n

unsafe def checkAll : CoreM Unit := do
  let base : Monad Id := inferInstance
  -- `OptionT.instMonad`
  let mkMonad : Unit → Monad Id → Monad (OptionT Id) := unsafeCast (← compiled ``OptionT.instMonad)
  let inst := mkMonad () base
  IO.println (repr (@script (OptionT Id) inst (step 100)).run)
  IO.println (repr (@script (OptionT Id) inst (step 5)).run)
  IO.println (repr (@script (OptionT Id) inst (step 0)).run)
  -- `OptionT.instAlternative`
  let mkAlt : Unit → Monad Id → Alternative (OptionT Id) :=
    unsafeCast (← compiled ``OptionT.instAlternative)
  let alt := mkAlt () base
  IO.println (repr (@alts (OptionT Id) inst alt (step 10)).run)
  IO.println (repr (@alts (OptionT Id) inst alt (step 6)).run)
  -- `OptionT.instMonadLift` and `OptionT.instMonadFunctor`
  let mkLift : Unit → Monad Id → MonadLift Id (OptionT Id) :=
    unsafeCast (← compiled ``OptionT.instMonadLift)
  IO.println (repr (@MonadLift.monadLift _ _ (mkLift () base) Nat (pure 8 : Id Nat)).run)
  let mkFunctor : Unit → MonadFunctor (StateM Nat) (OptionT (StateM Nat)) :=
    unsafeCast (← compiled ``OptionT.instMonadFunctor)
  let mapped := @MonadFunctor.monadMap _ _ (mkFunctor ()) Nat
    (fun {β} (x : StateM Nat β) => do modify (· + 100); x)
    (OptionT.mk (m := StateM Nat) (pure (some 7)))
  IO.println (repr (mapped.run.run 1))
  -- `OptionT.instMonadExceptOfPUnit` (`throw`, `tryCatch`)
  let mkExPUnit : Unit → Monad Id → MonadExceptOf PUnit (OptionT Id) :=
    unsafeCast (← compiled ``OptionT.instMonadExceptOfPUnit)
  let exPUnit := mkExPUnit () base
  IO.println (repr (@excepts PUnit (OptionT Id) inst exPUnit ⟨⟩ (step 50)).run)
  IO.println (repr (@excepts PUnit (OptionT Id) inst exPUnit ⟨⟩ (step 0)).run)
  -- `OptionT.instMonadExceptOf` over `Except String`
  let exBase : MonadExceptOf String (Except String : Type → Type) := inferInstance
  let exMonad : Monad (Except String : Type → Type) := inferInstance
  let mkEx : Unit → Unit → MonadExceptOf String (Except String : Type → Type) →
      MonadExceptOf String (OptionT (Except String)) :=
    unsafeCast (← compiled ``OptionT.instMonadExceptOf)
  let instE := mkMonad () (unsafeCast exMonad)
  let stepE (n : Nat) : OptionT (Except String) Nat :=
    OptionT.mk (m := Except String) (if n > 50 then .error s!"big {n}" else .ok (some (n + 1)))
  IO.println (repr (@excepts String (OptionT (Except String)) (unsafeCast instE) (mkEx () () exBase)
    "boom" stepE).run)
  -- `OptionT.instMonadAttach` over `Id`
  let attachBase : MonadAttach (Id : Type → Type) := inferInstance
  let mkAttach : Unit → Monad Id → MonadAttach (Id : Type → Type) → MonadAttach (OptionT Id) :=
    unsafeCast (← compiled ``OptionT.instMonadAttach)
  let attached := @MonadAttach.attach (OptionT Id) (mkAttach () base attachBase) Nat (step 20 13)
  IO.println (repr (attached.run.map (·.1)))
  IO.println (repr ((@MonadAttach.attach (OptionT Id) (mkAttach () base attachBase) Nat
    (step 0 13)).run.map (·.1)))
  -- `instMonadControlOptionTOfMonad`: `liftWith` and `restoreM`
  let mkControl : Unit → Monad Id → MonadControl Id (OptionT Id) :=
    unsafeCast (← compiled ``instMonadControlOptionTOfMonad)
  let control := mkControl () base
  let lifted : OptionT Id (Option Nat) := @MonadControl.liftWith Id (OptionT Id) control _
    (fun runInBase => (unsafeCast (runInBase (step 10 4)) : Id (Option Nat)))
  IO.println (repr lifted.run)
  let restored : OptionT Id Nat := @MonadControl.restoreM Id (OptionT Id) control Nat
    (unsafeCast (pure (some 9) : Id (Option Nat)))
  IO.println (repr restored.run)
  -- `OptionT.instInhabitedOfPure` and `instToBoolOption`
  let mkInhabited : Unit → Unit → Pure Id → Inhabited (OptionT Id Nat) :=
    unsafeCast (← compiled ``OptionT.instInhabitedOfPure)
  IO.println (repr (mkInhabited () () inferInstance).default.run)
  let toBool : Unit → ToBool (Option Nat) := unsafeCast (← compiled ``instToBoolOption)
  IO.println (repr ((toBool ()).toBool (some 3), (toBool ()).toBool none))
  -- `OptionT.run` and `OptionT.mk` as values
  let run : Unit → Unit → OptionT Id Nat → Option Nat := unsafeCast (← compiled ``OptionT.run)
  let mk : Unit → Unit → Option Nat → OptionT Id Nat := unsafeCast (← compiled ``OptionT.mk)
  IO.println (repr (run () () (mk () () (some 11))))

#eval checkAll
