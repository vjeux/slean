import Lean
open Lean

/-!
spec 002 FR29: `Init.Control.StateRef`'s compiled code is slean-init's Rust. Lean's compiler inlines
these instances and `@[inline]` functions at every use site, so each one is taken here as a value
(`evalConst`), applied, and used through generic code that cannot be specialized at it: the calls
reach the compiled lambdas and `_aux_N` functions. Covered: `StateRefT'.instMonad` (every field),
`instMonadStateOfOfMonadLiftTST` (`StateRefT'.get`, `set`, `modifyGet`), `instAlternativeOfMonad`,
`instMonadLift` (`StateRefT'.lift`), `instMonadFunctor`, `instMonadExceptOf`,
`instMonadAttachOfMonad`, `instMonadControlStateRefT'`, `instMonadFinallyStateRefT'`, and
`StateRefT'.run`/`run'`, all over `IO` (the alternative over `OptionT IO`). Everything prints what
reference Lean prints.
-/

abbrev M := StateRefT' IO.RealWorld Nat IO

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
  let c ← tryCatchThe ε (k 600) (fun _ => k 6)
  return [a, b, c]

/-- A step of `M`: reads the state through the reference and adds `n` to it. -/
def step (n : Nat) : M Nat := fun r => do
  let s ← (r.get : IO Nat)
  r.set (s + n)
  if n > 500 then throw (IO.userError s!"big {n} at {s}")
  return s + n

unsafe def compiled (n : Name) : CoreM NonScalar := evalConst NonScalar n

unsafe def checkAll : CoreM Unit := do
  let base : Monad IO := inferInstance
  let liftST : MonadLiftT (ST IO.RealWorld) IO := inferInstance
  let run : Unit → Unit → Unit → Monad IO → MonadLiftT (ST IO.RealWorld) IO → Unit → M (List Nat) →
      Nat → IO (List Nat × Nat) := unsafeCast (← compiled ``StateRefT'.run)
  let run2 : Unit → Unit → Unit → Monad IO → MonadLiftT (ST IO.RealWorld) IO → Unit →
      M (List Nat) → Nat → IO (List Nat) := unsafeCast (← compiled ``StateRefT'.run')
  -- `StateRefT'.instMonad`, run by `StateRefT'.run` and `run'`
  let mkMonad : Unit → Unit → Unit → Monad IO → Monad M := unsafeCast (← compiled ``StateRefT'.instMonad)
  let inst := mkMonad () () () base
  let optMonad : Monad (OptionT IO) := inferInstance
  let instO : Monad (StateRefT' IO.RealWorld Nat (OptionT IO)) := unsafeCast (mkMonad () () () (unsafeCast optMonad))
  IO.println (repr (← run () () () base liftST () (@script M inst step) 0))
  IO.println (repr (← run2 () () () base liftST () (@script M inst step) 100))
  -- `instMonadStateOfOfMonadLiftTST`
  let mkState : Unit → Unit → Unit → MonadLiftT (ST IO.RealWorld) IO → MonadStateOf Nat M :=
    unsafeCast (← compiled ``StateRefT'.instMonadStateOfOfMonadLiftTST)
  IO.println (repr (← run () () () base liftST () (@states M inst (mkState () () () liftST)) 5))
  -- `instAlternativeOfMonad` over `OptionT IO`
  let optAlt : Alternative (OptionT IO) := inferInstance
  let mkAlt : Unit → Unit → Unit → Alternative (OptionT IO) → Monad (OptionT IO) →
      Alternative (StateRefT' IO.RealWorld Nat (OptionT IO)) :=
    unsafeCast (← compiled ``StateRefT'.instAlternativeOfMonad)
  let stepO (n : Nat) : StateRefT' IO.RealWorld Nat (OptionT IO) Nat := fun r => do
    let s ← ((r.get : IO Nat) : OptionT IO Nat)
    ((r.set (s + 1) : IO Unit) : OptionT IO Unit)
    if n > 10 then failure else pure (n + s)
  let altO := mkAlt () () () optAlt optMonad
  let ref ← (ST.mkRef 0 : IO (IO.Ref Nat))
  let altsO := @alts _ instO altO stepO
  IO.println (repr (← (altsO ref).run))
  IO.println (repr (← (ref.get : IO Nat)))
  -- `instMonadLift` and `instMonadFunctor`
  let lift : MonadLift IO M := unsafeCast ((unsafeCast (← compiled ``StateRefT'.instMonadLift) :
    Unit → Unit → Unit → NonScalar) () () ())
  let lifted : M (List Nat) := do
    let v ← @MonadLift.monadLift IO M lift Nat (pure 8 : IO Nat)
    return [v]
  IO.println (repr (← run () () () base liftST () lifted 3))
  let functor : MonadFunctor IO M := unsafeCast ((unsafeCast (← compiled ``StateRefT'.instMonadFunctor) :
    Unit → Unit → Unit → NonScalar) () () ())
  let mapped : M (List Nat) := @MonadFunctor.monadMap IO M functor (List Nat)
    (fun {β} (x : IO β) => do IO.println "in monadMap"; x) (fun r => do return [← (r.get : IO Nat)])
  IO.println (repr (← run () () () base liftST () mapped 9))
  -- `instMonadExceptOf` over `IO.Error`
  let exBase : MonadExceptOf IO.Error IO := inferInstance
  let mkEx : Unit → Unit → Unit → Unit → MonadExceptOf IO.Error IO → MonadExceptOf IO.Error M :=
    unsafeCast (← compiled ``StateRefT'.instMonadExceptOf)
  IO.println (repr (← run () () () base liftST ()
    (@excepts IO.Error M inst (mkEx () () () () exBase) (IO.userError "boom") step) 0))
  -- `instMonadAttachOfMonad` over `IO`
  let attachBase : MonadAttach IO := inferInstance
  let mkAttach : Unit → Unit → Unit → Monad IO → MonadAttach IO → MonadAttach M :=
    unsafeCast (← compiled ``StateRefT'.instMonadAttachOfMonad)
  let attached : M (List Nat) := do
    let ⟨v, _⟩ ← @MonadAttach.attach M (mkAttach () () () base attachBase) Nat (step 6)
    return [v]
  IO.println (repr (← run () () () base liftST () attached 2))
  -- `instMonadControlStateRefT'`: `liftWith` and `restoreM`
  let control : MonadControl IO M := unsafeCast ((unsafeCast (← compiled ``instMonadControlStateRefT') :
    Unit → Unit → Unit → NonScalar) () () ())
  let controlled : M (List Nat) := do
    let v ← @MonadControl.liftWith IO M control Nat
      (fun runInBase => (unsafeCast (runInBase (step 4)) : IO Nat))
    let w ← @MonadControl.restoreM IO M control Nat (unsafeCast (pure 9 : IO Nat))
    return [v, w]
  IO.println (repr (← run () () () base liftST () controlled 10))
  -- `instMonadFinallyStateRefT'` over `IO`
  let finBase : MonadFinally IO := inferInstance
  let mkFinally : Unit → Unit → Unit → MonadFinally IO → MonadFinally M :=
    unsafeCast (← compiled ``instMonadFinallyStateRefT')
  let fin := mkFinally () () () finBase
  let finished : M (List Nat) := do
    let (a, b) ← @MonadFinally.tryFinally' M fin Nat Nat (step 3)
      (fun a? => fun r => do
        let s ← (r.get : IO Nat)
        return (match a? with | some a => a * 1000 | none => 1) + s)
    return [a, b]
  IO.println (repr (← run () () () base liftST () finished 1))
  let failed : M (List Nat) := do
    let (a, b) ← @MonadFinally.tryFinally' M fin Nat Nat (step 700)
      (fun a? => fun _ => do IO.println s!"finally {a?.isSome}"; return 0)
    return [a, b]
  let outcome ← (show IO String from do
    try
      let v ← run () () () base liftST () failed 1
      return toString (repr v)
    catch e => return s!"caught: {e}")
  IO.println outcome

#eval checkAll
