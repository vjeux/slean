/-!
spec 002 FR29: `Init.Control.Id`'s compiled code is slean-init's Rust: the identity monad's instance
(`map`, `mapConst`, `pure`, `seq`, `seqLeft`, `seqRight`, `bind`) reached through generic code,
`Id.run`, `Id.instOfNat`, `Id.instMonadLiftTOfPure`, and `ForIn.toArray`/`ForIn.toList` over a pure
`ForIn`. Everything prints what reference Lean prints.
-/

/-- Generic code over a monad, so the calls go through the instance's fields. -/
def useMonad {m : Type → Type} [Monad m] (x : m Nat) (f : Nat → m Nat) : m (List Nat) := do
  let a ← x
  let b ← f a
  let c ← (· + 1) <$> f b
  let d ← (fun (p q : Nat) => p * q) <$> pure a <*> f c
  let e ← pure b <* f 0
  let g ← f 1 *> pure c
  let h ← Functor.mapConst 42 (f 9)
  return [a, b, c, d, e, g, h]

#eval Id.run (useMonad (m := Id) (pure 3) (fun n => pure (n * 2)))
#eval (useMonad (m := Id) (pure 7) (fun n => pure (n + 10)) : Id (List Nat))

/-- `Id.run` of a `do` block with mutation and an early return. -/
def firstOver (xs : List Nat) (k : Nat) : Option Nat := Id.run do
  let mut seen := 0
  for x in xs do
    seen := seen + 1
    if x > k then return some (x * 100 + seen)
  return none

#eval firstOver [1, 5, 9, 2] 4
#eval firstOver [1, 2] 4

/-- A pure `ForIn` instance of our own, and `ForIn.toArray`/`toList` over it and over a list. -/
structure Upto where
  n : Nat

instance : ForIn Id Upto Nat where
  forIn u b f := do
    let mut acc := b
    for i in [0:u.n] do
      match ← f i acc with
      | .done a => return a
      | .yield a => acc := a
    return acc

#eval ForIn.toArray (Upto.mk 5)
#eval ForIn.toList (Upto.mk 4)
#eval ForIn.toArray [3, 1, 4, 1, 5]
#eval ForIn.toList #[2, 7, 1, 8]

/-- `Id.instOfNat`: a numeral at type `Id Nat`. -/
def five : Id Nat := 5
#eval five.run

/-- `Id.instMonadLiftTOfPure`: an `Id` action lifted into `Option` and `IO`. -/
def liftIt {m : Type → Type} [Monad m] [MonadLiftT Id m] (x : Id Nat) : m Nat := do
  let v ← liftM (n := m) x
  return v + 1

#eval (liftIt (m := Option) (pure 41) : Option Nat)
#eval show IO Unit from do
  let v ← liftIt (m := IO) (pure 99)
  IO.println v
