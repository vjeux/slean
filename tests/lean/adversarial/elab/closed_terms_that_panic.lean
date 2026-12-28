import Lean
open Lean

/-!
A constant whose computation panics: stock Lean's interpreter computes it once in each evaluation, and says the message each time.
-/
def bad : Nat := (#[1, 2, 3] : Array Nat)[7]!
/-- Reads the one that panics, and says nothing itself. -/
def reads : Nat := bad + 1
@[noinline] def useBad (n : Nat) : Nat := bad + n
@[noinline] def useReads (n : Nat) : Nat := reads + n

-- each use of a macro is an evaluation, each `#eval` one
macro "m_bad" : term => return quote (useBad 1)
#eval (m_bad, m_bad, m_bad, m_bad)
macro "m_both" : term => return quote (useBad 1 + useReads 1 + useBad 2)
#eval (m_both, m_both, m_both)
#eval useBad 5 + useBad 6
#eval useBad 7

def worse : Nat := panic! "worse"
/-- Comes to the constant late, and has run some thousand times by then. -/
@[noinline] def seldom (n : Nat) : Nat := if n == 4500 then worse + n else n % 7
@[noinline] def loop (n : Nat) : Nat := (List.range n).foldl (fun a i => (a + seldom i) % 1000003) 0
#eval loop 4000
#eval loop 5000
#eval loop 5000
macro "m_loop" : term => return quote (loop 5000)
#eval (m_loop, m_loop, m_loop)

-- a value that isn't a number, held by nobody but the evaluation
def list : List Nat := panic! "no list"
@[noinline] def useList (n : Nat) : List Nat := n :: list
macro "m_list" : term => return quote (useList 3).length
#eval (m_list, m_list, m_list)

/-- Its panic is said on another thread. -/
def inTask : Nat := (Task.spawn fun _ => (panic! "in a task" : Nat)).get
@[noinline] def useTask (n : Nat) : Nat := inTask + n
macro "m_task" : term => return quote (useTask 1)
#eval (m_task, m_task, m_task)
/-- A constant that holds a function: this panics where it's called, not as the constant is computed. -/
def holds : Nat × (Nat → Nat) := (3, fun n => if n > 0 then panic! "in a function" else n)
@[noinline] def useHeld (n : Nat) : Nat := holds.2 n + n
macro "m_held" : term => return quote (useHeld 1)
#eval (m_held, m_held, m_held)
