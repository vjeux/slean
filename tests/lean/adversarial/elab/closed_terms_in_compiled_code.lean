import Lean
open Lean Elab Command Term

/-!
A closed term that reads a reference, or makes one, asked by functions that are compiled just in time and by others that the interpreter runs.
Stock Lean's interpreter runs all of them and computes such a term once in each evaluation: from outside, by a macro that the elaborator
expands or an `#eval`; or in a task, by the closure that the task calls. A function that can come to such a term is never compiled here, since
compiled code doesn't know which evaluation it's in; and a closure over compiled code begins one.
-/

/-- A reference that each evaluation makes once: `cell ()` is a closed term. -/
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
/-- Counts it on by `n`: the sum so far in this evaluation. -/
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)

/-- Runs often: compiled just in time. -/
@[noinline] def add (n : Nat) : BaseIO Unit := (cell ()).modify (· + n)
/-- Runs once a call: interpreted. -/
@[noinline] def look : BaseIO Nat := (cell ()).get
unsafe def tallyImpl (n : Nat) : Nat := unsafeBaseIO do
  for i in [0:n] do add (i % 3)
  look
@[noinline, implemented_by tallyImpl] opaque tally (n : Nat) : Nat
macro "m_tally " n:num : term => return quote (tally n.getNat)
#eval (m_tally 4000, m_tally 4000, m_tally 30, m_tally 30)
#eval tally 30
#eval tally 30

/-- Runs often enough to be compiled; its closed term counts the generator on. -/
unsafe def hotImpl (n : Nat) : Nat := n + unsafeBaseIO (IO.rand 0 999)
@[noinline, implemented_by hotImpl] opaque hot (n : Nat) : Nat
def sum (n : Nat) : Nat := (List.range n).foldl (fun a i => (a * 31 + hot i) % 1000003) 0
macro "m_hot" : term => return quote (hot 0)
#eval IO.setRandSeed 5
#eval (m_hot, m_hot, m_hot)
#eval sum 5000
#eval (m_hot, m_hot, m_hot, m_hot)

@[noinline] def many (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for _ in [0:n] do r ← bump 1
  return r
def acts : Array (Nat → BaseIO Nat) := #[many, bump]
#eval show IO Unit from do IO.println s!"{← many 10}"
#eval show IO Unit from do IO.println s!"{(← IO.wait (← BaseIO.asTask (many 10)))}"
#eval show IO Unit from do
  for f in acts do IO.println s!"{← f 5}"
#eval show IO Unit from do
  for f in acts do IO.println s!"{← f 5}"

/-- Runs often, and names nothing that reads the cell. -/
@[noinline] def twice (f : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do
  let a ← f n
  let b ← f n
  return a * 1000 + b
@[noinline] def plain (n : Nat) : BaseIO Nat := pure (n % 7)
@[noinline] def warm (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:n] do r := (r + (← twice plain i)) % 1000
  return r
-- (from here on `twice` is compiled)
#eval show IO Unit from do IO.println s!"{← warm 5000}"

-- one call from outside, by a closure in a task: both calls of `f` have one cell
#eval show IO Unit from do
  let t ← BaseIO.asTask (twice bump 5)
  let u ← BaseIO.asTask (twice bump 5)
  IO.println s!"{← IO.wait t} {← IO.wait u} {← twice bump 5} {← twice bump 5}"
def acts' : Array (Nat → BaseIO Nat) := #[twice bump, twice plain]
#eval show IO Unit from do for f in acts' do IO.println s!"{← f 5}"

-- an evaluation in a task that begins another task, and one that nests closures
@[noinline] def nested (n : Nat) : BaseIO Nat := do
  let a ← twice bump n
  let t ← BaseIO.asTask (twice bump n)
  let b ← IO.wait t
  let c ← twice (twice bump) n
  return a + b * 1000000 + c * 1000000000000
#eval show IO Unit from do
  let t ← BaseIO.asTask (twice nested 1)
  IO.println s!"{← IO.wait t}"
  IO.println s!"{← twice nested 1}"
-- many at once, each with a value of its own
#eval show IO Unit from do
  let ts ← (List.range 200).mapM fun _ => BaseIO.asTask (twice (twice bump) 1)
  let mut all : List Nat := []
  for t in ts do
    let r ← IO.wait t
    unless all.contains r do all := r :: all
  IO.println s!"{all}"
-- an error in the middle of one, and the next after it
@[noinline] def fails (n : Nat) : IO Nat := do
  let a ← bump n
  if a > 3 then throw (IO.userError s!"past 3: {a}")
  return a
@[noinline] def tries (f : Nat → IO Nat) (n : Nat) : IO Nat := do
  let a ← f n
  let b ← f n
  return a + b
#eval show IO Unit from do
  for n in [1, 2, 3, 1] do
    match (← IO.wait (← IO.asTask (tries fails n))) with
    | .ok r => IO.println s!"{r}"
    | .error e => IO.println s!"{e}"
