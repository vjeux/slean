import Lean
open Lean Elab Command

/-!
Closures over compiled code, which a task calls: each is an evaluation of the environment that it was made in, whose constants all share that's
called from in there, whether a function is compiled or not. A closed term that holds a closure belongs to the evaluation that asks for it, too.
-/

/-- A reference that each evaluation makes once. -/
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)
@[noinline] def plain (n : Nat) : BaseIO Nat := pure (n % 7)
/-- Runs rarely: interpreted. -/
@[noinline] def rare (g : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do
  let a ← g n
  let b ← g n
  return a * 1000 + b
@[noinline] def once (g : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do return (← g n) + 1
/-- Runs often: compiled. -/
@[noinline] def outer (g : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do
  if n > 90000 then return (← rare g (n - 90000)) * 1000000 + (← once g (n - 90000))
  return (← g n) % 7
@[noinline] def warm (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:n] do r := (r + (← outer plain i)) % 1000
  return r
#eval show IO Unit from do IO.println s!"{← warm 6000}"
#eval show IO Unit from do
  let t ← BaseIO.asTask (outer bump 90001)
  let u ← BaseIO.asTask (do return (← outer bump 90001, ← bump 1, ← outer bump 90001))
  IO.println s!"{t.get} {u.get} {← outer bump 90001} {← bump 1}"
macro "m_t" : term => do
  return quote (unsafe (unsafeBaseIO (do let t ← BaseIO.asTask (outer bump 90002); let u ← BaseIO.mapTask (outer bump) (Task.pure 90003); return (t.get, u.get)) : Nat × Nat)).1
#eval (m_t, m_t)

/-! A constant that compiled code reads holds a closure over a function that runs the closure it's given. -/
@[noinline] def app (h : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do return (← h n) + 0
def table : Array ((Nat → BaseIO Nat) → Nat → BaseIO Nat) := #[app, fun h n => do discard (h n); h n]
@[noinline] def use (i : Nat) (h : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do (table[i % 2]?.getD app) h n
@[noinline] def warmUse (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:n] do r := (r + (← use i plain i)) % 1000
  return r
#eval show IO Unit from do IO.println s!"{← warmUse 6000}"
#eval show IO Unit from do IO.println s!"{← use 0 bump 1} {← use 1 bump 1} {← use 0 bump 1} {← bump 1}"
#eval show IO Unit from do
  let t ← BaseIO.asTask (use 0 bump 1)
  let u ← BaseIO.asTask (do return [← use 0 bump 1, ← use 1 bump 1, ← bump 1, ← use 1 bump 10])
  IO.println s!"{t.get} {u.get} {← use 1 bump 1} {← use 0 bump 1}"
