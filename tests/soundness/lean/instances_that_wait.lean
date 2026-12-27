-- by-definition: stock Lean's answer isn't asked
/-!
A type class instance that's made of a task's value waits for the task's end. slean's compiler took such an instance out of the branches that
use it, as it does with one that only puts values together or that's sure to end. So a program waited for a task that it never asks for, by
its definition, and never ended where that task doesn't. Here the task is a promise that's kept later.
-/
set_option warn.classDefReducibility false

class Num (α : Type) where
  n : Nat
@[noinline, nospecialize] def use (i : Num Nat) : Nat := i.n + 1

/-- Takes the task apart, by a function that only puts values together. -/
@[noinline, nospecialize] def apart (t : Task Nat) : Num Nat := match t with | .pure a => ⟨a⟩
/-- One that's meant for instances. -/
@[instance_reducible, noinline, nospecialize] def meant (t : Task Nat) : Num Nat := ⟨t.get + 0⟩
@[instance_reducible, noinline, nospecialize] def meantApart (t : Task Nat) : Num Nat := match t with | .pure a => ⟨a + 0⟩
/-- By another function, and by one that's handed on. -/
@[noinline, nospecialize] def value (t : Task Nat) : Nat := t.get + 0
@[instance_reducible, noinline, nospecialize] def inside (t : Task Nat) : Num Nat := ⟨value t⟩
@[noinline, nospecialize] def app (f : Task Nat → Nat) (t : Task Nat) : Nat := f t
@[instance_reducible, noinline, nospecialize] def handed (t : Task Nat) : Num Nat := ⟨app (fun t => t.get) t⟩
@[instance_reducible, noinline, nospecialize] def handedByName (t : Task Nat) : Num Nat := ⟨app Task.get t⟩
/-- A declared instance. -/
structure By (t : Task Nat) where
  value : Nat
@[noinline] instance declared (t : Task Nat) : Num (By t) := ⟨t.get⟩
@[noinline, nospecialize] def useOf (α : Type) [Num α] : Nat := Num.n α + 1

/-- What the task holds is the instance: for an argument, and for one that the call finds by itself. -/
instance : Nonempty (Num Nat) := ⟨⟨0⟩⟩
@[noinline] def held (t : Task (Num Nat)) (n : Nat) (k : Bool) : Nat :=
  if k then (if n > 100 then use t.get else n) else (if n > 100 then use t.get + 1 else n)
@[noinline, nospecialize] def find (α : Type) [Num α] : Nat := Num.n α + 1
@[noinline] def found (t : Task (Num Nat)) (n : Nat) (k : Bool) : Nat :=
  if k then (if n > 100 then @find Nat t.get else n) else (if n > 100 then @find Nat t.get + 1 else n)

/-- Two branches, each with the call behind a test. -/
@[noinline] def ask (way : Nat) (t : Task Nat) (n : Nat) (k : Bool) : Nat :=
  match way with
  | 0 => if k then (if n > 100 then use (apart t) else n) else (if n > 100 then use (apart t) + 1 else n)
  | 1 => if k then (if n > 100 then use (meant t) else n) else (if n > 100 then use (meant t) + 1 else n)
  | 2 => if k then (if n > 100 then use (meantApart t) else n) else (if n > 100 then use (meantApart t) + 1 else n)
  | 3 => if k then (if n > 100 then use (inside t) else n) else (if n > 100 then use (inside t) + 1 else n)
  | 4 => if k then (if n > 100 then use (handed t) else n) else (if n > 100 then use (handed t) + 1 else n)
  | 5 => if k then (if n > 100 then use (handedByName t) else n) else (if n > 100 then use (handedByName t) + 1 else n)
  | _ => if k then (if n > 100 then useOf (By t) else n) else (if n > 100 then useOf (By t) + 1 else n)

def main : IO Unit := do
  let p : IO.Promise Nat ← IO.Promise.new
  let q : IO.Promise (Num Nat) ← IO.Promise.new
  let t := p.result!
  let i := q.result!
  IO.println s!"{(List.range 7).map fun way => (ask way t 3 true, ask way t 4 false)}"
  IO.println s!"{held i 3 true} {held i 4 false} {found i 3 true} {found i 4 false}"
  p.resolve 5
  q.resolve ⟨5⟩
  IO.println s!"{(List.range 7).map fun way => (ask way t 300 true, ask way t 400 false)}"
  IO.println s!"{held i 300 true} {held i 400 false} {found i 300 true} {found i 400 false}"
#eval main
