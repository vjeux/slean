-- by-definition: stock Lean's answer isn't asked
/-!
A type class instance is computed before the branches that use it, so that it's computed once. Where a function gives an instance and gets
one of its own by calling itself behind a test, slean's compiler took that call out of the branch as well: it ran before the test, and so
did the next one, without an end.
-/
set_option warn.classDefReducibility false

class Num (α : Type) where
  n : Nat

/-- The same call in two branches, each behind its test. -/
def swap (a b : Nat) (k : Bool) : Num Nat :=
  if k then (if a < b then ⟨(swap b a k).n + 1⟩ else ⟨a⟩) else (if a < b then ⟨(swap b a k).n + 2⟩ else ⟨a⟩)
termination_by b - a

/-- By the structure of its argument, and by another function of the group. -/
def down (n : Nat) (k : Bool) : Num Nat :=
  match n with
  | 0 => ⟨7⟩
  | n+1 => if k then (if n % 2 = 0 then ⟨(down n k).n + 1⟩ else ⟨(down n k).n + 3⟩) else ⟨(down n k).n + 5⟩
mutual
def even (n : Nat) (k : Bool) : Num Nat :=
  if n = 0 then ⟨0⟩ else if k then ⟨(odd (n - 1) k).n + 1⟩ else ⟨(odd (n - 1) k).n + 2⟩
termination_by n
def odd (n : Nat) (k : Bool) : Num Nat :=
  if n = 0 then ⟨100⟩ else if k then ⟨(even (n - 1) k).n + 1⟩ else ⟨(even (n - 1) k).n + 2⟩
termination_by n
end

/-- In a local function, as an argument of another function, and of one that runs it. -/
def within (a b : Nat) (k : Bool) : Num Nat :=
  let next : Unit → Num Nat := fun _ => if a < b then within b a k else ⟨3⟩
  if a < b then (if k then ⟨(next ()).n + 1⟩ else ⟨(next ()).n + 2⟩) else ⟨a⟩
termination_by b - a
@[noinline, nospecialize] def twice (i : Num Nat) : Num Nat := ⟨i.n * 2⟩
@[noinline, nospecialize] def run (f : Nat → Num Nat) (n : Nat) : Num Nat := ⟨(f n).n + n⟩
def handed (a b : Nat) (k : Bool) : Num Nat :=
  if a < b then (if k then ⟨(twice (handed b a k)).n + 1⟩ else ⟨(twice (handed b a k)).n + 2⟩) else ⟨a⟩
termination_by b - a
def called (n : Nat) (k : Bool) : Num Nat :=
  match n with
  | 0 => ⟨1⟩
  | n+1 => if k then ⟨(run (fun i => ⟨(called n k).n * i⟩) 3).n + 1⟩ else ⟨(run (fun i => ⟨(called n k).n * i⟩) 3).n + 2⟩
instance : Inhabited (Num Nat) := ⟨⟨0⟩⟩
partial def unchecked (a b : Nat) (k : Bool) : Num Nat :=
  if a < b then (if k then ⟨(unchecked b a k).n + 1⟩ else ⟨(unchecked b a k).n + 2⟩) else ⟨a⟩

/-- One that never ends, computed for one number alone: by its name, given to another function, behind a definition that's declared as an
instance, as another name of it, and by a local function. -/
partial def forever (n : Nat) : Num Nat := ⟨(forever (n + 1)).n + 1⟩
@[noinline] def byName (a : Nat) (k : Bool) : Nat :=
  if k then (if a = 0 then (forever a).n else 1) else (if a = 0 then (forever a).n else 2)
@[noinline, nospecialize] def asked (f : Nat → Num Nat) (a : Nat) (k : Bool) : Nat :=
  if k then (if a = 0 then (f a).n else 1) else (if a = 0 then (f a).n else 2)
structure At (a : Nat) where
  value : Nat
instance ofForever (a : Nat) : Num (At a) := ⟨(forever a).n⟩
@[noinline, nospecialize] def number (α : Type) [Num α] : Nat := Num.n α
@[noinline] def found (a : Nat) (k : Bool) : Nat :=
  if k then (if a = 0 then number (At a) else 1) else (if a = 0 then number (At a) else 2)
@[noinline] def renamed (a : Nat) (k : Bool) : Nat :=
  let other := @forever
  if k then (if a = 0 then (other a).n else 1) else (if a = 0 then (other a).n else 2)
/-- By a name that a function has together with its first argument: it's the second one that never ends, and only that is called. -/
@[reducible] def second (_ h : Unit → Num Nat) : Num Nat := h ()
@[noinline] def inOrder (n : Nat) : Nat :=
  let ofOne := second fun _ => ⟨n⟩
  let h : Unit → Num Nat := fun _ => ⟨(forever n).n⟩
  match n with
  | 0 => (ofOne h).n
  | 1 => (ofOne h).n + 2
  | _ => 5
@[noinline] def locally (a : Nat) (k : Bool) : Nat :=
  let f := fun n : Nat => (⟨(forever (n * a)).n⟩ : Num Nat)
  if k then (if a = 0 then (f a).n else 1) else (if a = 0 then (f a).n else 2)

/-! A declared instance that comes to one that never ends by a detour. -/
partial def foreverN (n : Nat) : Nat := foreverN (n + 1) + 1
class Detour (α : Type) where
  n : Nat
structure By (way a : Nat) where
  value : Nat
@[noinline] unsafe def forced (a : Nat) : Detour (By 1 a) := ⟨foreverN a⟩
@[implemented_by forced] instance byForce (a : Nat) : Detour (By 1 a) := ⟨0⟩
structure Holder where
  f : Nat → Nat
@[noinline] def holder : Holder := ⟨foreverN⟩
instance byField (a : Nat) : Detour (By 2 a) := ⟨holder.f a⟩
@[noinline, nospecialize] def app (f : Nat → Nat) (a : Nat) : Nat := f a
instance byArgument (a : Nat) : Detour (By 3 a) := ⟨app foreverN a⟩
@[noinline, nospecialize] def app2 (f : Nat → Nat → Nat) (a : Nat) : Nat := f a a
instance byLambda (a : Nat) : Detour (By 4 a) := ⟨app2 (fun x _ => foreverN x) a⟩
instance byMap (a : Nat) : Detour (By 5 a) := ⟨([a, 1].map foreverN).length⟩
@[noinline, nospecialize] def way (α : Type) [Detour α] : Nat := Detour.n α
@[noinline] def ways (a k : Nat) : Nat :=
  match k with
  | 1 => if a = 0 then way (By 1 a) else 1
  | 2 => if a = 0 then way (By 2 a) else 2
  | 3 => if a = 0 then way (By 3 a) else 3
  | 4 => if a = 0 then way (By 4 a) else 4
  | 5 => if a = 0 then way (By 5 a) else 5
  | _ => if a = 0 then way (By 1 a) + way (By 2 a) + way (By 3 a) + way (By 4 a) + way (By 5 a) else 6
-- two of a block, asked about in either order, where one comes to it through the other
mutual
@[instance_reducible] def one (a n : Nat) : Num Nat := match n with
  | 0 => ⟨a⟩
  | n+1 => ⟨(two a n).n + (if a = 7 then 1 else (forever a).n)⟩
@[instance_reducible] def two (a n : Nat) : Num Nat := match n with
  | 0 => ⟨a⟩
  | n+1 => ⟨(one a n).n + 1⟩
end
@[noinline] def both (a n k : Nat) : Nat :=
  match k with
  | 0 => if a = 7 then (one a n).n else 1
  | 1 => if a = 7 then (two a n).n else 2
  | _ => if a = 7 then (one a n).n + (two a n).n else 3

/-- An instance that only holds the function is computed once, as before. -/
inductive Tree where
  | node (value : Nat) (children : List Tree)
partial def Tree.eq : Tree → Tree → Bool
  | .node a as, .node b bs =>
    have : BEq Tree := ⟨Tree.eq⟩
    if a = 0 then as == bs else a == b && as == bs

theorem down_eq : (down 5 true).n = 16 := by decide

def main : IO Unit := do
  IO.println s!"{(swap 1 2 true).n} {(swap 1 2 false).n} {(swap 2 1 true).n} {(down 5 true).n} {(down 3 false).n}"
  IO.println s!"{(even 4 true).n} {(odd 4 false).n} {(within 1 2 true).n} {(within 1 2 false).n} {(within 2 1 true).n}"
  IO.println s!"{(handed 1 2 true).n} {(handed 1 2 false).n} {(called 2 true).n} {(called 2 false).n}"
  IO.println s!"{byName 1 true} {byName 1 false} {asked forever 1 true} {found 1 false} {renamed 1 true} {locally 1 false} {inOrder 3}"
  IO.println s!"{(List.range 7).map (ways 1)} {both 1 3 0} {both 1 3 1} {both 1 3 2} {both 7 3 0} {both 7 3 1}"
  let (one, two) := (Tree.node 1 [.node 2 []], Tree.node 0 [.node 2 []])
  IO.println s!"{(unchecked 1 2 true).n} {one.eq one} {two.eq (.node 0 [])}"
#eval main
