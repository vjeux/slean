import Lean
open Lean

/-!
spec 002 FR29: `Init.Control.Except`'s compiled code is slean-init's Rust. Lean's compiler inlines
these instances and `@[inline]` functions at every use site, so each one is taken here as a value
(`evalConst`), applied, and used through generic code that cannot be specialized at it: the calls
reach the compiled lambdas. Covered: `Except`'s operations (`pure`, `map`, `mapError`, `bind`,
`toBool`, `isOk`, `toOption`, `tryCatch`, `orElseLazy`, the `map` match splitter) and
`Except.instMonad`; `ExceptT`'s operations (`run`/`mk`, `runK`, `runCatch`, `pure`, `bindCont`,
`bind`, `map`, `lift`, `tryCatch`, `adapt`) and instances (`instMonad`, `instMonadFunctor`,
`instMonadLift`, `instMonadLiftExcept`, `MonadExceptOf` both ways, `Inhabited`, `MonadControl`,
`ExceptT.finally`, `MonadAttach`); `instMonadExceptOfExcept`, `instMonadAttachExcept`,
`MonadExcept.orelse'`, `observing`, `liftExcept`, `tryFinally` and `Id.finally`. Everything prints
what reference Lean prints.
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

/-- `throw` and `tryCatch` of `MonadExceptOf ε m`, through the instance argument. -/
def excepts {ε : Type} {m : Type → Type} [Monad m] [MonadExceptOf ε m] (e : ε) (k : Nat → m Nat) :
    m (List Nat) := do
  let a ← tryCatchThe ε (k 1) (fun _ => k 100)
  let b ← tryCatchThe ε (throwThe ε e) (fun _ => k 4)
  let c ← tryCatchThe ε (k 60) (fun _ => k 6)
  return [a, b, c]

/-- An `Except String Nat` step: an error past 50. -/
def stepE (n : Nat) : Except String Nat := if n > 50 then .error s!"big {n}" else .ok (n + 1)

/-- An `ExceptT String (StateM Nat) Nat` step: counts calls in the state, an error past 50. -/
def stepT (n : Nat) : ExceptT String (StateM Nat) Nat :=
  ExceptT.mk fun s => (if n > 50 then .error s!"big {n} at {s}" else .ok (n + s), s + 1)

unsafe def compiled (n : Name) : CoreM NonScalar := evalConst NonScalar n

unsafe def checkAll : CoreM Unit := do
  -- `Except`'s operations
  let pure' : Unit → Unit → Nat → Except String Nat := unsafeCast (← compiled ``Except.pure)
  let map' : Unit → Unit → Unit → (Nat → Nat) → Except String Nat → Except String Nat :=
    unsafeCast (← compiled ``Except.map)
  let mapError' : Unit → Unit → Unit → (String → String) → Except String Nat → Except String Nat :=
    unsafeCast (← compiled ``Except.mapError)
  let bind' : Unit → Unit → Unit → Except String Nat → (Nat → Except String Nat) → Except String Nat :=
    unsafeCast (← compiled ``Except.bind)
  let toBool' : Unit → Unit → Except String Nat → Bool := unsafeCast (← compiled ``Except.toBool)
  let isOk' : Unit → Unit → Except String Nat → Bool := unsafeCast (← compiled ``Except.isOk)
  let toOption' : Unit → Unit → Except String Nat → Option Nat := unsafeCast (← compiled ``Except.toOption)
  let tryCatch' : Unit → Unit → Except String Nat → (String → Except String Nat) → Except String Nat :=
    unsafeCast (← compiled ``Except.tryCatch)
  let orElseLazy' : Unit → Unit → Except String Nat → (Unit → Except String Nat) → Except String Nat :=
    unsafeCast (← compiled ``Except.orElseLazy)
  let splitter : Unit → Unit → Unit → Except String Nat → (String → Nat) → (Nat → Nat) → Nat :=
    unsafeCast (← compiled (((`_private.Init.Control.Except).num 0) ++ `Except.map.match_1.splitter))
  let ok5 : Except String Nat := .ok 5
  let err : Except String Nat := .error "e"
  IO.println (repr (pure' () () 7, map' () () () (· * 3) ok5, map' () () () (· * 3) err))
  IO.println (repr (mapError' () () () (· ++ "!") ok5, mapError' () () () (· ++ "!") err))
  IO.println (repr (bind' () () () ok5 stepE, bind' () () () err stepE, bind' () () () (.ok 70) stepE))
  IO.println (repr (toBool' () () ok5, toBool' () () err, isOk' () () ok5, isOk' () () err))
  IO.println (repr (toOption' () () ok5, toOption' () () err))
  IO.println (repr (tryCatch' () () ok5 (fun _ => .ok 0), tryCatch' () () err (fun e => .ok e.length)))
  IO.println (repr (orElseLazy' () () ok5 (fun _ => .ok 0), orElseLazy' () () err (fun _ => .ok 9)))
  IO.println (repr (splitter () () () ok5 String.length (· + 100), splitter () () () err String.length (· + 100)))
  -- `Except.instMonad`
  let exMonad : Unit → Monad (Except String) := unsafeCast (← compiled ``Except.instMonad)
  IO.println (repr (@script (Except String) (exMonad ()) stepE))
  IO.println (repr (@script (Except String) (exMonad ()) (fun n => if n == 6 then .error "six" else stepE n)))
  IO.println (repr (@script (Except String) (exMonad ()) (fun n => if n == 0 then .error "zero" else stepE n)))
  -- `ExceptT.instMonad` over `StateM Nat`, and `ExceptT`'s operations
  let stMonad : Monad (StateM Nat) := inferInstance
  let mkMonad : Unit → Unit → Monad (StateM Nat) → Monad (ExceptT String (StateM Nat)) :=
    unsafeCast (← compiled ``ExceptT.instMonad)
  let inst := mkMonad () () stMonad
  IO.println (repr ((@script _ inst stepT).run.run 0))
  IO.println (repr ((@script _ inst (fun n => if n == 6 then stepT 99 else stepT n)).run.run 0))
  let runK : Unit → Unit → Unit → Unit → Monad (StateM Nat) → ExceptT String (StateM Nat) Nat →
      (Nat → StateM Nat String) → (String → StateM Nat String) → StateM Nat String :=
    unsafeCast (← compiled ``ExceptT.runK)
  IO.println (repr ((runK () () () () stMonad (stepT 5) (fun n => pure s!"ok {n}") (fun e => pure e)).run 1))
  IO.println (repr ((runK () () () () stMonad (stepT 55) (fun n => pure s!"ok {n}") (fun e => pure e)).run 1))
  let runCatch : Unit → Unit → Monad (StateM Nat) → ExceptT Nat (StateM Nat) Nat → StateM Nat Nat :=
    unsafeCast (← compiled ``ExceptT.runCatch)
  IO.println (repr ((runCatch () () stMonad (ExceptT.mk fun s => (.error 77, s))).run 1,
    (runCatch () () stMonad (ExceptT.mk fun s => (.ok 66, s))).run 1))
  let lift : Unit → Unit → Monad (StateM Nat) → Unit → StateM Nat Nat → ExceptT String (StateM Nat) Nat :=
    unsafeCast (← compiled ``ExceptT.lift)
  IO.println (repr ((lift () () stMonad () (fun s => (s * 10, s + 1))).run.run 4))
  let adapt : Unit → Unit → Monad (StateM Nat) → Unit → Unit → (String → Nat) →
      ExceptT String (StateM Nat) Nat → ExceptT Nat (StateM Nat) Nat :=
    unsafeCast (← compiled ``ExceptT.adapt)
  IO.println (repr ((adapt () () stMonad () () String.length (stepT 60)).run.run 2,
    (adapt () () stMonad () () String.length (stepT 6)).run.run 2))
  let run : Unit → Unit → Unit → ExceptT String Id Nat → Id (Except String Nat) := unsafeCast (← compiled ``ExceptT.run)
  let mk : Unit → Unit → Unit → Id (Except String Nat) → ExceptT String Id Nat := unsafeCast (← compiled ``ExceptT.mk)
  IO.println (repr (run () () () (mk () () () (.ok 12))))
  -- `ExceptT.instMonadLift`, `instMonadLiftExcept`, `instMonadFunctor`
  let mkLift : Unit → Unit → Monad (StateM Nat) → MonadLift (StateM Nat) (ExceptT String (StateM Nat)) :=
    unsafeCast (← compiled ``ExceptT.instMonadLift)
  IO.println (repr ((@MonadLift.monadLift _ _ (mkLift () () stMonad) Nat (fun s => (s + 5, s))).run.run 3))
  let mkLiftEx : Unit → Unit → Monad (StateM Nat) → MonadLift (Except String) (ExceptT String (StateM Nat)) :=
    unsafeCast (← compiled ``ExceptT.instMonadLiftExcept)
  IO.println (repr ((@MonadLift.monadLift _ _ (mkLiftEx () () stMonad) Nat (.error "lifted")).run.run 3))
  let mkFunctor : Unit → Unit → MonadFunctor (StateM Nat) (ExceptT String (StateM Nat)) :=
    unsafeCast (← compiled ``ExceptT.instMonadFunctor)
  let mapped := @MonadFunctor.monadMap _ _ (mkFunctor () ()) Nat
    (fun {β} (x : StateM Nat β) => do modify (· + 100); x) (stepT 7)
  IO.println (repr (mapped.run.run 1))
  -- `MonadExceptOf` instances: `ExceptT` over a base `MonadExceptOf`, `ExceptT`'s own, `Except`'s
  let exBase : MonadExceptOf String (Except String : Type → Type) := inferInstance
  let mkExT : Unit → Unit → Unit → MonadExceptOf String (Except String : Type → Type) →
      MonadExceptOf String (ExceptT Nat (Except String)) :=
    unsafeCast (← compiled ``instMonadExceptOfExceptT)
  let instTE : Monad (ExceptT Nat (Except String)) := unsafeCast (mkMonad () () (unsafeCast (exMonad ())))
  let stepTE (n : Nat) : ExceptT Nat (Except String) Nat :=
    ExceptT.mk (if n > 50 then .error s!"big {n}" else if n == 4 then .ok (.error 44) else .ok (.ok (n + 1)))
  IO.println (repr (@excepts String _ instTE (mkExT () () () exBase) "boom" stepTE).run)
  let mkExOwn : Unit → Unit → Monad (StateM Nat) → MonadExceptOf String (ExceptT String (StateM Nat)) :=
    unsafeCast (← compiled ``instMonadExceptOfExceptTOfMonad)
  IO.println (repr ((@excepts String _ inst (mkExOwn () () stMonad) "boom" stepT).run.run 0))
  let mkExExcept : Unit → MonadExceptOf String (Except String) := unsafeCast (← compiled ``instMonadExceptOfExcept)
  IO.println (repr (@excepts String (Except String) (exMonad ()) (mkExExcept ()) "boom" stepE))
  -- `instInhabitedExceptTOfMonad`
  let mkInhabited : Unit → Unit → Unit → Monad (StateM Nat) → Inhabited String →
      Inhabited (ExceptT String (StateM Nat) Nat) :=
    unsafeCast (← compiled ``instInhabitedExceptTOfMonad)
  IO.println (repr ((mkInhabited () () () stMonad ⟨"dflt"⟩).default.run.run 8))
  -- `MonadExcept.orelse'`, `observing`, `liftExcept` over `Except String`
  let meBase : MonadExcept String (Except String) := inferInstance
  let orelse : Unit → Unit → MonadExcept String (Except String) → Unit → Except String Nat →
      Except String Nat → Bool → Except String Nat := unsafeCast (← compiled ``MonadExcept.orelse')
  IO.println (repr (orelse () () meBase () (.error "a") (.error "b") true,
    orelse () () meBase () (.error "a") (.error "b") false,
    orelse () () meBase () (.error "a") (.ok 3) true, orelse () () meBase () (.ok 1) (.ok 3) true))
  let observing : Unit → Unit → Unit → Monad (Except String) → MonadExcept String (Except String) →
      Except String Nat → Except String (Except String Nat) := unsafeCast (← compiled ``observing)
  IO.println (repr (observing () () () (exMonad ()) meBase (.ok 2), observing () () () (exMonad ()) meBase (.error "x")))
  let liftExcept : Unit → Unit → Unit → MonadExceptOf String (ExceptT String (StateM Nat)) →
      Pure (ExceptT String (StateM Nat)) → Except String Nat → ExceptT String (StateM Nat) Nat :=
    unsafeCast (← compiled ``liftExcept)
  IO.println (repr ((liftExcept () () () (mkExOwn () () stMonad) inst.toApplicative.toPure (.ok 4)).run.run 0,
    (liftExcept () () () (mkExOwn () () stMonad) inst.toApplicative.toPure (.error "no")).run.run 0))
  -- `instMonadControlExceptTOfMonad`
  let mkControl : Unit → Unit → Monad (StateM Nat) → MonadControl (StateM Nat) (ExceptT String (StateM Nat)) :=
    unsafeCast (← compiled ``instMonadControlExceptTOfMonad)
  let control := mkControl () () stMonad
  let lifted : ExceptT String (StateM Nat) (Except String Nat) :=
    @MonadControl.liftWith _ _ control _ (fun runInBase => (unsafeCast (runInBase (stepT 4)) : StateM Nat (Except String Nat)))
  IO.println (repr (lifted.run.run 10))
  let restored : ExceptT String (StateM Nat) Nat :=
    @MonadControl.restoreM _ _ control Nat (unsafeCast (pure (.error "r") : StateM Nat (Except String Nat)))
  IO.println (repr (restored.run.run 10))
  -- `Id.finally`, `tryFinally`, `ExceptT.finally` over `Id`
  let idFinally : MonadFinally Id := unsafeCast (← compiled ``Id.finally)
  IO.println (repr (@MonadFinally.tryFinally' Id idFinally Nat Nat (5 : Nat) (fun a? => a?.getD 0 + 1)))
  let tryFinally : Unit → Unit → Unit → MonadFinally Id → Functor (Id : Type → Type) → Id Nat → Id Nat →
      Id Nat :=
    unsafeCast (← compiled ``tryFinally)
  IO.println (tryFinally () () () idFinally inferInstance (8 : Nat) (9 : Nat))
  let mkFinally : Unit → Unit → MonadFinally Id → Monad (Id : Type → Type) →
      MonadFinally (ExceptT String Id) :=
    unsafeCast (← compiled ``ExceptT.finally)
  let fin := mkFinally () () idFinally inferInstance
  let tf (x : ExceptT String Id Nat) (h : Option Nat → ExceptT String Id Nat) :=
    (@MonadFinally.tryFinally' (ExceptT String Id) fin Nat Nat x h).run
  IO.println (repr (tf (ExceptT.mk (.ok 3)) (fun a? => ExceptT.mk (.ok (a?.getD 0 + 10))),
    tf (ExceptT.mk (.error "x")) (fun a? => ExceptT.mk (.ok (a?.getD 0 + 10)))))
  IO.println (repr (tf (ExceptT.mk (.ok 3)) (fun _ => ExceptT.mk (.error "h")),
    tf (ExceptT.mk (.error "x")) (fun _ => ExceptT.mk (.error "h"))))
  -- `instMonadAttachExcept`, `instMonadAttachExceptTOfMonad`
  let attachEx : Unit → MonadAttach (Except String) := unsafeCast (← compiled ``instMonadAttachExcept)
  IO.println (repr ((@MonadAttach.attach (Except String) (attachEx ()) Nat (.ok 5)).map (·.1),
    (@MonadAttach.attach (Except String) (attachEx ()) Nat (.error "a")).map (·.1)))
  let attachId : MonadAttach (Id : Type → Type) := inferInstance
  let mkAttachT : Unit → Unit → Monad (Id : Type → Type) → MonadAttach (Id : Type → Type) →
      MonadAttach (ExceptT String Id) :=
    unsafeCast (← compiled ``instMonadAttachExceptTOfMonad)
  IO.println (repr ((@MonadAttach.attach (ExceptT String Id) (mkAttachT () () inferInstance attachId) Nat
    (ExceptT.mk (.ok 6))).run.map (·.1)))

#eval checkAll
