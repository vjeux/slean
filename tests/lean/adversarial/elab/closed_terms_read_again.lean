import Lean
open Lean

/-!
A closed term of a program's can read something that is another the next time, or make a reference. Stock Lean's interpreter computes
each once for a call from outside, as when the elaborator expands a macro, and again for the next one.
-/

/-- The next number of the generator that `IO.rand` has: a closed term of its own, which counts it on. -/
unsafe def nextImpl (_ : Unit) : Nat := unsafeBaseIO (IO.rand 0 999999)
@[implemented_by nextImpl] opaque next (_ : Unit) : Nat

macro "m_next" : term => return quote (next ())

#eval IO.setRandSeed 37
-- three expansions, three numbers
#eval (m_next, m_next, m_next)
example : m_next ≠ m_next := by decide
-- the same call: one number
#eval (List.range 3).map fun _ => next ()
#eval (Array.range 3).map fun i => (i, next ())

/-- A reference that's made once for each call. -/
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 7)
@[implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat

/-- Twice the same one within a call: `n` more than 7. (No closed term itself.) -/
unsafe def countImpl (n : Nat) : Nat := unsafeBaseIO do
  (cell ()).modify (· + n)
  (cell ()).get
@[implemented_by countImpl] opaque count (n : Nat) : Nat

macro "m_count " n:num : term => return quote (count n.getNat)

#eval (m_count 1, m_count 10, m_count 100)
#eval (count 1, count 10, count 100)

/-- What a closed term reads of another one that reads. -/
unsafe def outerImpl (_ : Unit) : Nat × Nat := (next (), next () + 1)
@[implemented_by outerImpl] opaque outer (_ : Unit) : Nat × Nat

macro "m_outer" : term => return quote (outer ())

#eval (m_outer, m_outer)

/-- One that reads nothing is the same each time. -/
def table : Array Nat := (Array.range 1000).map (· ^ 2)
macro "m_table " n:num : term => return quote (table[n.getNat]!)

#eval (m_table 3, m_table 31, m_table 3)
