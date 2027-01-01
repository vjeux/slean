/-!
Adversarial IR test (spec 006 FR16, spec 015 FR130): functions that take an object apart. Lean's compiler counts each field that such a function needs, and
then releases the object. Compiled code asks first whether anybody else holds the object: if nobody does, the fields that were counted just go over to the
function, and the others are released. Each function here is given objects that are its own alone, that somebody else holds, too, that many threads have, and
that are constants', whose fields nobody else holds or somebody does. `dbgTraceIfShared` says of each thing that goes on, and in the end of each that was in an
object beside it, whether it's counted more than once: so a reference too many shows, and one too few leaves somebody with what's gone. Fields are the same thing
twice, small numbers and large ones, other objects' fields, and functions. (Of a type with one constructor Lean's code doesn't say which one an object has. So
these have two.)
-/

inductive Two where
  | none
  | two (a b : Array Nat)

inductive Many where
  | none
  | many (a : Array Nat) (t : Two) (n : Nat) (s : String) (k : UInt8) (w : USize) (f : Nat → Nat)

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

/-- Says whether somebody else has it, and gives it back with one more. -/
@[noinline] def more (what : String) (a : Array Nat) : Array Nat := (dbgTraceIfShared s!"  {what} has others" a).push a.size
@[noinline] def joined (what : String) (a b : Array Nat) : Array Nat := more what a ++ more what b
@[noinline] def three (what : String) (a b c : Array Nat) : Nat := (more what a).size + (more what b).size + (more what c).size

/-! Some of the fields, all of them, one of them more than once, and none. -/

@[noinline] def first : Two → Array Nat
  | .none => #[]
  | .two a _ => more "first" a
@[noinline] def second : Two → Array Nat
  | .none => #[]
  | .two _ b => more "second" b
@[noinline] def both : Two → Array Nat
  | .none => #[]
  | .two a b => joined "both" a b
@[noinline] def crossed : Two → Array Nat
  | .none => #[]
  | .two a b => joined "crossed" b a
@[noinline] def oneTwice : Two → Array Nat
  | .none => #[]
  | .two _ b => joined "oneTwice" b b
@[noinline] def oneThrice : Two → Nat
  | .none => 0
  | .two a b => three "oneThrice" a b a
@[noinline] def neither : Two → Nat
  | .none => 0
  | .two a b => a.size * 100 + b.size
@[noinline] def onSomeWays (x : Two) (k : Nat) : Array Nat :=
  match x with
  | .none => #[]
  | .two a b => if k == 0 then more "onSomeWays" a else if k == 1 then more "onSomeWays" b else if k == 2 then joined "onSomeWays" a b else #[k]

/-! Larger objects: numbers among the fields, a small one, one that may be either, and a function. -/

@[noinline] def text (what : String) (n : Nat) (s : String) : String :=
  s!"{what}: {(dbgTraceIfShared "  the number has others" n) % 1000007} {dbgTraceIfShared "  the text has others" s}"
@[noinline] def ofMany : Many → String
  | .none => ""
  | .many _ _ n s k w _ => text "ofMany" n s ++ s!" {k} {w}"
@[noinline] def apply (f : Nat → Nat) (a : Array Nat) : Nat := f (more "apply" a).size
@[noinline] def withFunction : Many → Nat
  | .none => 0
  | .many a _ _ _ k _ f => apply f a + k.toNat
/-- A field of what's in a field: that one is released whole. -/
@[noinline] def deeper : Many → Array Nat
  | .many a (.two b _) .. => joined "deeper" b a
  | _ => #[]
@[noinline] def inner : Many → Two
  | .many _ (.two _ b) .. => .two #[] b
  | _ => .none

/-! What's read before something else runs, and counted behind it. -/

@[noinline] def sum (a : Array Nat) : Nat := a.foldl (· + ·) 0
@[noinline] def behind : Two → Array Nat
  | .none => #[]
  | .two a b =>
    let n := sum b
    if n > 100 then more "behind" a else joined "behind" a b

/-! Trees and lists, one object after the other. -/

def Tree.build : Nat → Nat → Tree
  | 0, _ => .leaf
  | d + 1, n => .node (build d (2 * n)) n (build d (2 * n + 1))
/-- Takes the tree apart as it goes. -/
@[noinline] def Tree.flat (t : Tree) (to : Array Nat) : Array Nat :=
  match t with
  | .leaf => to
  | .node l v r => r.flat ((l.flat to).push v)
@[noinline] def Tree.turned : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node r.turned v l.turned
@[noinline] def lastTwo : List (Array Nat) → Array Nat → Array Nat
  | [], to => to
  | [a], to => joined "lastTwo" a to
  | a :: b :: rest, to => if a.size > b.size then lastTwo rest (more "lastTwo" a) else lastTwo (b :: rest) to

def constant : Two := .two #[1, 2, 3] #[4]
def constantMany : Many := .many #[5] constant (2 ^ 80) "constant" 7 8 (· * 3)

/-- Of a number that the program doesn't know: nothing here is worked out while it's compiled. -/
@[noinline] def two (n : Nat) : Two := .two (Array.range n) (Array.replicate (n + 1) n)
@[noinline] def many (n : Nat) : Many :=
  .many (Array.range n) (two (n + 1)) (if n % 2 == 0 then n else 2 ^ (70 + n)) ("".pushn 'x' n) n.toUInt8 n.toUSize (· + n)

def ofTwo (n : Nat) (x : Two) : String :=
  s!"{first x} {second x} {both x} {crossed x} {oneTwice x} {oneThrice x} {neither x} {onSomeWays x (n % 4)} {behind x}"
def ofAll (x : Many) : String := s!"{ofMany x} {withFunction x} {deeper x} {second (inner x)}"

/-- `f` of an object of its own alone; of one with a field that somebody else has, who's the only one in the end; with one thing twice; of one that somebody else
has; and of a constant. -/
@[noinline] def each (name : String) (n : Nat) (f : Two → Array Nat) : IO Unit := do
  IO.println s!"{name}: {f (two n)}"
  let kept := Array.range (n + 2)
  IO.println s!"{name}, a field kept: {f (.two kept (Array.range n))} {f (.two (Array.range n) kept)} {f (.two kept kept)}"
  IO.println s!"{name}, and then: {more "what was kept" kept}"
  let whole := two (n + 1)
  IO.println s!"{name}, kept: {f whole} {neither whole}"
  IO.println s!"{name}, and then: {both whole}"
  IO.println s!"{name}, a constant: {f constant} {neither constant}"

def main (args : List String) : IO Unit := do
  let n := args.length + 3
  for (name, f) in [("first", first), ("second", second), ("both", both), ("crossed", crossed), ("oneTwice", oneTwice), ("behind", behind)] do
    each name n f
  for k in List.range 5 do
    each s!"on way {k}" n (onSomeWays · k)
  IO.println s!"{oneThrice (two n)} {neither (two n)} {oneThrice constant}"
  IO.println s!"{ofMany (many n)}, {ofMany (many (n + 1))}, {ofMany constantMany}"
  IO.println s!"{withFunction (many n)} {withFunction constantMany} {deeper (many n)} {deeper constantMany}"
  IO.println s!"{second (inner (many n))} {second (inner constantMany)}"
  let (a, b, s) := (Array.range n, Array.range (n + 1), "".pushn 'y' n)
  let x := Many.many a (.two b b) (2 ^ 90 + n) s 1 2 (· + b.size)
  IO.println s!"all: {ofAll x}, {ofAll x}, {ofAll constantMany}"
  IO.println s!"all: {withFunction x}"
  IO.println s!"and then: {more "a" a} {more "b" b} {dbgTraceIfShared "  s has others" s}"
  -- what threads share, and what one gives to another
  let shared := two n
  let several := many n
  let tasks := (List.range 8).map fun k => Task.spawn fun _ => s!"{neither shared} {ofTwoOfThreads k shared} {neither (two k)} {several matches .none}"
  for t in tasks do IO.println t.get
  let given := (Task.spawn fun _ => two (n + 3)).get
  IO.println s!"given: {neither given} {(onSomeWays given 2).size}"
  -- trees and lists, their own and kept
  let tree := Tree.build 6 n
  IO.println s!"{(tree.turned.flat #[]).size} {(Tree.build 5 n).flat #[n]} {sum (tree.flat #[])}"
  let lists := (List.range 9).map fun k => Array.range ((k * 5 + n) % 7)
  IO.println s!"{lastTwo lists #[]} {lastTwo ((List.range 6).map fun k => Array.range (6 - k)) #[n]} {lists.map (·.size)}"
where
  /-- (Who has what then is another thing at each run.) -/
  ofTwoOfThreads (k : Nat) : Two → Nat
    | .none => 0
    | .two a b => (if k % 2 == 0 then a ++ b else b ++ a).foldl (· * 3 + ·) k

#eval main []
#eval main ["one"]
