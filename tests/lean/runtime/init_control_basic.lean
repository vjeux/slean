import Lean
open Lean

/-!
spec 002 FR29: `Init.Control.Basic`'s monadic functions are slean-init's Rust. Lean's compiler
inlines most of them at every use site, so each one is taken here as a value (`evalConst`) and
applied: `Functor.mapRev`, `Functor.discard`, `Bind.bindLeft`, `Bind.kleisliRight`,
`Bind.kleisliLeft`, `ForInStep.value`, `guard`, `optional`, `controlAt`, `control`,
`instForInOfForIn'`, `instMonadControlTOfMonadControl`, `instMonadControlTOfPure`,
`instOrElseOfAlternative` and `instToBoolBool`. Everything prints what reference Lean prints.
-/

unsafe def compiled (n : Name) : CoreM NonScalar := evalConst NonScalar n

/-- A `ForIn'` instance of our own over a range, passing a membership proof the loop ignores. -/
structure Upto where
  n : Nat

instance : Membership Nat Upto where
  mem u i := i < u.n

instance : ForIn' Id Upto Nat inferInstance where
  forIn' u b f := Id.run do
    let mut acc := b
    for h : i in [0:u.n] do
      match f i (by exact (Membership.get_elem_helper h rfl)) acc with
      | .done a => return a
      | .yield a => acc := a
    return acc

unsafe def checkAll : CoreM Unit := do
  let optF : Functor (Option : Type → Type) := inferInstance
  let mapRev : Unit → Functor (Option : Type → Type) → Unit → Unit → Option Nat → (Nat → Nat) → Option Nat :=
    unsafeCast (← compiled ``Functor.mapRev)
  IO.println (repr (mapRev () optF () () (some 4) (· * 10), mapRev () optF () () none (· * 10)))
  let discard : Unit → Unit → Functor (Option : Type → Type) → Option Nat → Option Unit :=
    unsafeCast (← compiled ``Functor.discard)
  IO.println (repr (discard () () optF (some 4), discard () () optF none))
  let optB : Bind (Option : Type → Type) := inferInstance
  let half (n : Nat) : Option Nat := if n % 2 == 0 then some (n / 2) else none
  let bindLeft : Unit → Unit → Unit → Bind (Option : Type → Type) → (Nat → Option Nat) → Option Nat →
      Option Nat := unsafeCast (← compiled ``Bind.bindLeft)
  IO.println (repr (bindLeft () () () optB half (some 8), bindLeft () () () optB half (some 7)))
  let kleisliRight : Unit → Unit → Unit → Unit → Bind (Option : Type → Type) → (Nat → Option Nat) →
      (Nat → Option Nat) → Nat → Option Nat := unsafeCast (← compiled ``Bind.kleisliRight)
  let kleisliLeft : Unit → Unit → Unit → Unit → Bind (Option : Type → Type) → (Nat → Option Nat) →
      (Nat → Option Nat) → Nat → Option Nat := unsafeCast (← compiled ``Bind.kleisliLeft)
  let inc (n : Nat) : Option Nat := some (n + 1)
  IO.println (repr (kleisliRight () () () () optB inc half 7, kleisliRight () () () () optB inc half 8))
  IO.println (repr (kleisliLeft () () () () optB inc half 8, kleisliLeft () () () () optB inc half 7))
  let value : Unit → ForInStep Nat → Nat := unsafeCast (← compiled ``ForInStep.value)
  IO.println (repr (value () (.done 3), value () (.yield 9)))
  let optA : Alternative (Option : Type → Type) := inferInstance
  let guard' : Unit → Alternative (Option : Type → Type) → Unit → Bool → Option Unit :=
    unsafeCast (← compiled ``guard)
  IO.println (repr (guard' () optA () true, guard' () optA () false))
  let optional' : Unit → Alternative (Option : Type → Type) → Unit → Option Nat → Option (Option Nat) :=
    unsafeCast (← compiled ``optional)
  IO.println (repr (optional' () optA () (some 5), optional' () optA () none))
  let orElse : Unit → Unit → Alternative (Option : Type → Type) → OrElse (Option Nat) :=
    unsafeCast (← compiled ``instOrElseOfAlternative)
  IO.println (repr ((orElse () () optA).orElse none (fun _ => some 2), (orElse () () optA).orElse (some 1) (fun _ => some 2)))
  let toBool : ToBool Bool := unsafeCast (← compiled ``instToBoolBool)
  IO.println (repr (toBool.toBool true, toBool.toBool false))
  -- `instForInOfForIn'`, over our `ForIn'` instance
  let mkForIn : Unit → Unit → Unit → Membership Nat Upto →
      ForIn' (Id : Type → Type) Upto Nat inferInstance →
      ForIn Id Upto Nat := unsafeCast (← compiled ``instForInOfForIn')
  let fi := mkForIn () () () inferInstance inferInstance
  IO.println (repr (@ForIn.forIn Id Upto Nat fi Nat (Upto.mk 5) 0 (fun i acc => .yield (acc + i))))
  IO.println (repr (@ForIn.forIn Id Upto Nat fi Nat (Upto.mk 9) 0
    (fun i acc => if i > 3 then .done (acc * 100) else .yield (acc + i))))
  -- `instMonadControlTOfPure`, `instMonadControlTOfMonadControl`, `controlAt`, `control`
  let mkPure : Unit → Pure (IO : Type → Type) → MonadControlT IO IO := unsafeCast (← compiled ``instMonadControlTOfPure)
  let ctlIO := mkPure () inferInstance
  let lifted ← (@MonadControlT.liftWith IO IO ctlIO Nat (fun run => do
    let r ← run (pure 41 : IO Nat)
    pure (unsafeCast r + 1)) : IO Nat)
  IO.println lifted
  let restored ← (@MonadControlT.restoreM IO IO ctlIO Nat (unsafeCast (7 : Nat)) : IO Nat)
  IO.println restored
  let outer : MonadControl IO (StateT Nat IO) := inferInstance
  let mkT : Unit → Unit → Unit → MonadControl IO (StateT Nat IO) → MonadControlT IO IO →
      MonadControlT IO (StateT Nat IO) := unsafeCast (← compiled ``instMonadControlTOfMonadControl)
  let ctlT := mkT () () () outer ctlIO
  let bindS : Bind (StateT Nat IO) := inferInstance
  let controlAt : Unit → Unit → MonadControlT IO (StateT Nat IO) → Bind (StateT Nat IO) → Unit →
      ((∀ {β}, StateT Nat IO β → IO NonScalar) → IO NonScalar) → StateT Nat IO Nat :=
    unsafeCast (← compiled ``controlAt)
  let control : Unit → Unit → MonadControlT IO (StateT Nat IO) → Bind (StateT Nat IO) → Unit →
      ((∀ {β}, StateT Nat IO β → IO NonScalar) → IO NonScalar) → StateT Nat IO Nat :=
    unsafeCast (← compiled ``control)
  let step : StateT Nat IO Nat := fun s => pure (s * 2, s + 1)
  let (v, s) ← (controlAt () () ctlT bindS () (fun run => run step)).run 5
  IO.println s!"{v} {s}"
  let (v, s) ← (control () () ctlT bindS () (fun run => run step)).run 6
  IO.println s!"{v} {s}"

#eval checkAll
