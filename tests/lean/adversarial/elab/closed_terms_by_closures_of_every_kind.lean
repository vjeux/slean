import Lean
open Lean Elab Command

/-!
Closures over functions that run a closure, one of each kind that compiled code calls in its own way: with one parameter up to more than a closure can have,
with parameters and results that aren't objects, with one that's only borrowed; made by the interpreter and by compiled code, given their
arguments at once or one after the other. Each is called where it was made, in a task, and in an evaluation of another environment, and says which evaluation
that was: a reference that each evaluation makes once counts the calls.
-/

unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)
abbrev F := Nat → BaseIO Nat
@[noinline] def plain : F := fun n => pure (n % 7)

/-- `of_n f x₁ … xₙ` runs `f` on the first and on the last one, and adds all. -/
macro "of " n:num : command => do
  let xs : Array Ident := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"x{i}")
  let (x, y) := (xs[0]!, xs.back!)
  let sum ← xs.foldlM (fun s x => `($s + $x)) (← `(0))
  let name := mkIdent (.mkSimple s!"of_{n.getNat}")
  `(@[noinline] def $name (f : F) $[($xs : Nat)]* : BaseIO Nat := do return (← f $x) * 100000 + (← f $y) * 100 + ($sum) % 100)
of 1
of 2
of 5
of 9
of 11
of 12
of 13
of 14
of 15
of 18

/-- The closures: each lacks its last argument. -/
@[noinline] def all (f : F) : List F := [
  of_1 f,
  of_2 f 1,
  of_5 f 1 1 1 1,
  of_9 f 1 1 1 1 1 1 1 1,
  of_11 f 1 1 1 1 1 1 1 1 1 1,
  of_12 f 1 1 1 1 1 1 1 1 1 1 1,
  of_13 f 1 1 1 1 1 1 1 1 1 1 1 1,
  of_14 f 1 1 1 1 1 1 1 1 1 1 1 1 1,
  of_15 f 1 1 1 1 1 1 1 1 1 1 1 1 1 1,
  of_18 f 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1]
/-- Each is called once more with the same arguments, as closures are that somebody else holds. -/
@[noinline] def run (fs : List F) (n : Nat) : BaseIO (List Nat) := do
  let mut r := []
  for f in fs do r := (← f n) :: (← f n) :: r
  return r.reverse
@[noinline] def warm (k : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:k] do r := (r + (← run (all plain) i).length + (all plain).length) % 1000
  return r

@[noinline] def bytes (f : F) (x : UInt8) (y : Bool) : BaseIO UInt64 := do
  return (← f x.toNat).toUInt64 * 1000 + (← f (if y then 1 else 2)).toUInt64
@[noinline] def sizes (f : F) (x : USize) (y : Float) : BaseIO Bool := do return (← f x.toNat) + (← f y.toUInt64.toNat) % 2 == 0
@[noinline] def small (f : F) (x : UInt16) (c : Char) : BaseIO UInt8 := do return ((← f x.toNat) * 10 + (← f c.toNat)).toUInt8
@[noinline] def lent (f : F) (s : @& String) (n : Nat) : BaseIO Nat := do return (← f s.length) * 1000 + (← f n)
@[noinline] def steps (f : Nat → Nat → Nat → BaseIO Nat) (n : Nat) : BaseIO (Nat → Nat → BaseIO Nat) := do discard (f n n n); return f n
@[noinline] def three (f : F) (a b c : Nat) : BaseIO Nat := do return (← f a) * 10000 + (← f b) * 100 + (← f c)
@[noinline] def other (f : F) (n : Nat) : BaseIO (List Nat) := do
  let b := bytes f n.toUInt8
  let s := sizes f n.toUSize
  let m := small f n.toUInt16
  let l := lent f "abc"
  let t ← steps (three f) n
  let u := t n
  return [(← b true).toNat, (← b false).toNat, (← s 1).toNat, (← s 2).toNat, (← m 'a').toNat, (← m 'b').toNat, ← l n, ← l n, ← u n, ← u n, ← t 1 2]
/-- Those over functions that have a boxed version, made by compiled code. -/
@[noinline] def boxed (f : F) (n : Nat) : List F × List (Bool → BaseIO UInt64) × List (Float → BaseIO Bool) :=
  ([lent f "abcd", lent f "ab"], [bytes f n.toUInt8, bytes f 2], [sizes f n.toUSize])
@[noinline] def warmOther (k : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:k] do r := (r + (← other plain (i % 100)).length + (boxed plain i).1.length) % 1000
  return r

/-- Interpreted code makes them and calls them, then a task does, and then nobody. -/
elab "#rounds" : command => do
  logInfo m!"{← run (all bump) 1} {← other bump 1}"
  let fs := all bump
  let t ← BaseIO.asTask (run fs 1)
  let u ← BaseIO.asTask (other bump 1)
  logInfo m!"{t.get} {u.get}"
#rounds
#eval show IO Unit from do IO.println s!"{← warm 2000} {← warmOther 4000}"
#rounds
#rounds

/-! What one environment made is called in the evaluations of others. -/
def kept : List F := all bump ++ (boxed bump 1).1
def keptBytes : List (Bool → BaseIO UInt64) := (boxed bump 1).2.1 ++ [bytes bump 1, bytes bump 2]
def keptSizes : List (Float → BaseIO Bool) := (boxed bump 1).2.2 ++ [sizes bump 2]
def keptLent : F := lent bump "abcd"
elab "#others" : command => do
  let env ← getEnv
  let get (α) (n : Name) : CommandElabM α := do
    match unsafe (env.evalConst α {} n) with
    | .ok f => pure f
    | .error e => throwError e
  let fs ← get (List F) ``kept
  let bs ← get (List (Bool → BaseIO UInt64)) ``keptBytes
  let l ← get F ``keptLent
  discard <| bump 5000
  let mut r := []
  for b in bs do r := (← b true) :: (← b false) :: r
  for b in ← get (List (Float → BaseIO Bool)) ``keptSizes do r := (← b 1).toUInt64 :: (← b 2).toUInt64 :: r
  logInfo m!"{← run fs 1} {r} {← l 1} {← run (fs.drop 3 ++ all bump) 1} {← bump 1}"
  let t ← BaseIO.asTask (do return (← run fs 1, ← l 1, ← bump 1))
  logInfo m!"{t.get}"
#others
#others
