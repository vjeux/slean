/-!
Adversarial IR test (spec 006 FR16, spec 015 FR127, spec 048 FR22): `(xs.push v, xs.size)`. Stock Lean keeps `xs` for the question behind the call, so `push` finds two holders and copies
all of it. Compiled code asks first and gives `xs` away. Each function here does that on some of its ways, and is given arrays, strings and the like that are its own alone, that somebody
keeps, that are constants, and that threads share. What was kept must stay as it was, and each length is that of before the call. Then those where nothing may change: `xs` is read
otherwise behind the call, or a function takes it that isn't one of the runtime's own, and what it's given is an array only where a value says so.
-/

/-- One that nobody knows here: it changes an array, gives it back, or gives another one. -/
@[noinline] def change (a : Array Nat) (v : Nat) : Array Nat :=
  if v % 4 == 0 then a else if v % 4 == 1 then a.push v else if v % 4 == 2 then a.pop else #[v, a.size]
@[noinline] def look (a : @& Array Nat) : Nat := a.foldl (· + ·) a.size

/-! ## The length is asked for before the call -/

@[noinline] def pushed (a : Array Nat) (v : Nat) : Array Nat × Nat := (a.push v, a.size)
@[noinline] def pushedTwo (a b : Array Nat) (v : Nat) : (Array Nat × Array Nat) × Nat × Nat := ((a.push v, b.push (v + 1)), a.size, b.size)
/-- One behind the other: what the first call returns is given to the next one. -/
@[noinline] def pushedTwice (a : Array Nat) (v : Nat) : Array Nat × Nat × Nat :=
  let b := a.push v
  (b.push (v + 1), a.size, b.size)
@[noinline] def pushedItsSize (a : Array Nat) : Array Nat × Nat := (a.push a.size, a.size)
@[noinline] def written (a : Array Nat) (i v : Nat) : Array Nat × Nat := (a.set! i v, a.size)
@[noinline] def writtenThere (a : Array Nat) (i : Nat) (h : i < a.size) (v : Nat) : Array Nat × Nat := (a.set i v, a.size)
@[noinline] def popped (a : Array Nat) : Array Nat × Nat := (a.pop, a.size)
@[noinline] def swapped (a : Array Nat) (i j : Nat) : Array Nat × Nat := (a.swapIfInBounds i j, a.size)
@[noinline] def words (a : Array String) (s : String) : Array String × Nat × USize := (a.push s, a.size, a.usize)
@[noinline] def letter (s : String) (c : Char) : String × Nat × Nat := (s.push c, s.length, s.utf8ByteSize)
@[noinline] def joined (s t : String) : String × Nat × Nat := (s ++ t, s.length, t.length)
@[noinline] def bytes (b : ByteArray) (x : UInt8) : ByteArray × Nat × USize := (b.push x, b.size, b.usize)
@[noinline] def byteAt (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray × Nat := (b.set! i x, b.size)
@[noinline] def floats (b : FloatArray) (x : Float) : FloatArray × Nat := (b.push x, b.size)
/-- Somebody else is called between the two. -/
@[noinline] def between (a : Array Nat) (v : Nat) : Array Nat × Nat :=
  let b := a.push v
  let k := look b
  (b, a.size * 1000 + k)
/-- On one way it's asked, on another it's given on, on a third nobody wants it. -/
@[noinline] def onSomeWays (a : Array Nat) (v : Nat) : Array Nat × Nat :=
  let b := a.push v
  match v % 3 with
  | 0 => (b, a.size)
  | 1 => (b.push a.size, b.size)
  | _ => (b, 7)

structure Names where
  names : Array String := #[]
  ids : List (String × Nat) := []

@[noinline] def Names.add (t : Names) (s : String) : Names := { names := t.names.push s, ids := (s, t.names.size) :: t.ids }

/-- In a state, where a step may fail behind the change. -/
@[noinline] def step (v : Nat) : EStateM String (Array Nat × Nat) Nat := do
  modify fun (a, _) => (a.push v, a.size)
  if v % 7 == 5 then throw s!"no {v}: {(← get).2}"
  return (← get).2

/-! ## Nothing changes -/

@[noinline] def readAgain (a : Array Nat) (v : Nat) : Array Nat × Nat × Nat := (a.push v, a.size, a[0]!)
@[noinline] def given (a : Array Nat) (v : Nat) : Array Nat × Array Nat × Nat := (a.push v, a, a.size)
@[noinline] def bySomebody (a : Array Nat) (v : Nat) : Array Nat × Nat := (change a v, a.size)
@[noinline] def toItself (s : String) : String × Nat := (s ++ s, s.length)
@[noinline] def asARow (g : Array (Array Nat)) (r : Array Nat) : Array (Array Nat) × Nat := (g.push r, r.size)
/-- The question stands behind the point where two ways meet. -/
@[noinline] def behindBoth (a : Array Nat) (v : Nat) : Array Nat × Nat :=
  let b := a.push v
  let k := if v % 2 == 0 then look b else if v % 3 == 0 then v else b.size
  (b, a.size * 1000 + k)

/-- An array only where `b` says so; else a number, for which there's no object. -/
def Either (b : Bool) : Type := match b with
  | true => Array Nat
  | false => Nat

@[noinline] def keep {α : Type} (x : α) : List α := [x]
@[noinline] def sizeIfAny (b : Bool) (x : Either b) : List (Either b) × Nat :=
  let l := keep x
  match b, x, l with
  | true, (a : Array Nat), l => (l, a.size)
  | false, (n : Nat), l => (l, n)

/-! ## The program -/

def fresh (n : Nat) : Array Nat := (Array.range n).map (· * 3 % 11)
def constant : Array Nat := #[4, 5, 6]
def constantName : String := "häuschen"

/-- What `f` gives of an array that's its own, of one that's kept, and of a constant; and the last two as they are now. -/
def three {α : Type} [ToString α] (what : String) (n : Nat) (f : Array Nat → α) : IO Unit := do
  let kept := fresh n
  IO.println s!"{what}: {f (fresh n)} {f kept} {f constant} {kept} {constant}"

def all (n : Nat) : IO Unit := do
  for v in [0, 1, 2, 5, 9] do
    three "pushed" n (pushed · v)
    three "pushedTwo" n fun a => (pushedTwo a (fresh v) v, pushedTwo a a v, pushedTwo (fresh v) a v)
    three "pushedTwice" n (pushedTwice · v)
    three "pushedItsSize" n pushedItsSize
    three "written" (n + 2) (written · (v % 3) (v + 100))
    three "writtenThere" (n + 2) fun a => if h : v % 3 < a.size then writtenThere a (v % 3) h v else (a, 0)
    three "popped" n popped
    three "swapped" n (swapped · 0 v)
    three "between" n (between · v)
    three "onSomeWays" n (onSomeWays · v)
    three "readAgain" n fun a => readAgain (a.push 1) v
    three "given" n (given · v)
    three "bySomebody" n (bySomebody · v)
    three "asARow" n (asARow #[#[v]] ·)
    three "behindBoth" n (behindBoth · v)
    three "step" n fun a => match (step v).run (a, 0) with
      | .ok m (b, k) => s!"{m} {b} {k}"
      | .error e (b, k) => s!"{e} {b} {k}"
  for s in ["", "a", "häuschen", "x€y", String.ofList (List.replicate n 'ß')] do
    let own := s!"{s}{n}"
    IO.println s!"{letter own 'c'} {letter s 'ä'} {letter constantName '€'} {joined own s} {joined s own} {toItself s} {toItself own} {own} {s} {constantName}"
    let ws := #["w", s]
    IO.println s!"{words ws own} {words #[] s} {ws}"
  let b := ByteArray.mk #[1, 2, 3]
  let f := FloatArray.mk #[0.5, 2.25]
  let (b1, k, u) := bytes b 9
  let (b2, k2, _) := bytes (ByteArray.mk #[n.toUInt8]) 8
  IO.println s!"{b1.data} {k} {u} {b2.data} {k2} {(byteAt b 1 7).1.data} {(byteAt (ByteArray.mk #[1]) 0 7).2} {(floats f 1.5).1.data} {(floats (FloatArray.mk #[1.0]) 2.0).2} {b.data} {f.data}"
  IO.println s!"{(sizeIfAny true (fresh n)).2} {(sizeIfAny false (5 : Nat)).2} {(sizeIfAny false (2 ^ 70 : Nat)).2} {(sizeIfAny true constant).2} {(sizeIfAny false (n : Nat)).2}"
  -- long enough for a loop to be compiled while it runs
  let mut t : Names := {}
  let mut last := t
  for i in [0:4000] do
    t := t.add s!"n{i % 700}"
    if i % 1500 == 1499 then last := t
  IO.println s!"{t.names.size} {hash (toString t.ids)} {last.names.size} {hash (toString last.ids)} {hash (toString (t.names, last.names))}"
  let mut a := fresh n
  let mut sum := 0
  for i in [0:4000] do
    let (b, k) := if i % 3 == 0 then pushed a i else if i % 3 == 1 then onSomeWays a i else popped a
    a := b
    sum := sum + k
  IO.println s!"{a.size} {sum} {hash (toString a)}"
  -- arrays that threads share
  let shared := fresh 40
  let name := s!"name {n}"
  let tasks := (List.range 8).map fun i => Task.spawn fun _ =>
    (List.range 80).foldl (fun h k => mixHash h (hash (toString (pushed shared (i + k), pushedTwice shared k, letter name 'x', words #[name] name)))) 7
  IO.println s!"tasks: {tasks.map Task.get} {shared} {name}"
  let made := Task.spawn fun _ => fresh 3
  IO.println s!"a task's: {pushed made.get 9} {pushed (Task.spawn fun _ => fresh 2).get 9} {made.get}"

def main (args : List String) : IO Unit := all (args.length + 4)

#eval main []
