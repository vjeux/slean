import Std.Data.HashMap
/-!
Adversarial IR test (spec 006 FR16, spec 015 FR24, FR25): objects that a function makes, hands to others and then
needs no more. Compiled code keeps such an object in the function's stack frame when nobody can hold it
afterwards. Here somebody does: each function below is lent an object (`@&`) and lets it out, in every way a
program has; or its maker does, once that function has returned. The object is read again when its maker has
returned and the stack was written over.
-/

/-- An object whose fields are objects, but for a small number (one with a field of a few bytes isn't kept in
the stack frame). -/
structure Item where
  id : Nat
  name : String
  next : Option (Nat × String)
  code : Nat
  deriving BEq, Inhabited

/-- The item that belongs to `i`. Inlined: the function that asks for one makes it. -/
@[inline] def item (i : Nat) : Item :=
  { id := i, name := toString i, next := some (i + 1, "after"), code := 2 ^ 80 + i }

/-- Whether `x` is the item that belongs to `i`. -/
@[noinline] def isItem (i : Nat) (x : Item) : Bool :=
  x.id == i && x.name == toString i && x.next == some (i + 1, "after") && x.code == 2 ^ 80 + i

/-- Reads an item, and keeps nothing: what an object in the stack frame is for. -/
@[noinline] def look (x : Item) : Nat := x.id + x.name.length + x.code % 10

/-- Writes over the stack below its caller, with other items. -/
@[noinline] def scrub (depth : Nat) (seed : Nat) : Nat :=
  match depth with
  | 0 => seed
  | n + 1 =>
    let x : Item := { id := seed, name := "", next := none, code := 9 }
    let below := scrub n (seed * 3 % 1009)
    below + look x

/-- No: asked first by each function below, so that none is short enough to become a part of its caller. -/
@[inline] def busy (x : @& Item) : Bool :=
  let n := x.id
  (n * 3 + 1) % 7 == 7 || (n * 5 + 2) % 11 == 11 || (n * 7 + 3) % 13 == 13 || (n * 9 + 4) % 17 == 17

/-! One object, let out by the function it's lent to. Each maker asks for its item's `look` last, so the item
isn't its callee's to keep. -/

@[noinline] def itself (x : @& Item) : Item := if busy x then default else x
@[noinline] def makeItself (i : Nat) : Item × Nat :=
  let x := item i; let y := itself x; (y, look x)

@[noinline] def within (x : @& Item) : Option (Item × Nat) := if busy x then none else some (x, 1)
@[noinline] def makeWithin (i : Nat) : Item × Nat :=
  let x := item i
  match within x with
  | some (y, _) => (y, look x)
  | none => (default, look x)

@[noinline] def closure (x : @& Item) : Unit → Item := if busy x then default else fun _ => x
@[noinline] def makeClosure (i : Nat) : (Unit → Item) × Nat :=
  let x := item i; let f := closure x; (f, look x)

@[noinline] def lazily (x : @& Item) : Thunk Item := if busy x then .pure default else Thunk.mk fun _ => x
@[noinline] def makeLazily (i : Nat) : Thunk Item × Nat :=
  let x := item i; let t := lazily x; (t, look x)

@[noinline] def later (x : @& Item) : Task Item :=
  if busy x then .pure default
  else Task.spawn (prio := .dedicated) fun _ => if scrub 20 (x.id + 1) == 0 then default else x
@[noinline] def makeLater (i : Nat) : Task Item × Nat :=
  let x := item i; let t := later x; (t, look x)

@[noinline] def pushed (xs : Array Item) (x : @& Item) : Array Item := if busy x then xs else xs.push x
@[noinline] def makePushed (xs : Array Item) (i : Nat) : Array Item × Nat :=
  let x := item i; let xs := pushed xs x; (xs, look x)

@[noinline] def written (xs : Array Item) (at_ : Nat) (x : @& Item) : Array Item :=
  if busy x then xs else xs.set! at_ x
@[noinline] def makeWritten (xs : Array Item) (at_ i : Nat) : Array Item × Nat :=
  let x := item i; let xs := written xs at_ x; (xs, look x)

@[noinline] def repeated (x : @& Item) : Array Item := if busy x then #[] else Array.replicate 3 x
@[noinline] def makeRepeated (i : Nat) : Array Item × Nat :=
  let x := item i; let xs := repeated x; (xs, look x)

/-- What an array gives where it has nothing: the item itself. -/
@[noinline] def missing (xs : @& Array Item) (at_ : Nat) (x : @& Item) : Item :=
  if busy x then default else xs.getD at_ x
@[noinline] def makeMissing (xs : Array Item) (at_ i : Nat) : Item × Nat :=
  let x := item i; let y := missing xs at_ x; (y, look x)
@[noinline] def makeMissing2 (xs : Array Item) (at_ i : Nat) : Item × Nat :=
  let x := item i
  let _ : Inhabited Item := ⟨x⟩
  let y := xs[at_]!
  (y, look x)

@[noinline] def entered (m : Std.HashMap Nat Item) (x : @& Item) : Std.HashMap Nat Item :=
  if busy x then m else m.insert x.id x
@[noinline] def makeEntered (m : Std.HashMap Nat Item) (i : Nat) : Std.HashMap Nat Item × Nat :=
  let x := item i; let m := entered m x; (m, look x)

/-- One of two items, by a path that both take. -/
@[noinline] def either (x : @& Item) (y : @& Item) (n : Nat) : Item × Nat :=
  let z := if n % 3 == 0 then x else if n % 3 == 1 then y else if x.id > y.id then x else y
  (z, z.id)
@[noinline] def makeEither (i n : Nat) : Item × Nat :=
  let x := item i; let y := item (i + 1); let z := either x y n; (z.1, look x + look y)

/-! Two functions that hand the item to each other, until one keeps it. -/
mutual
@[noinline] partial def there (x : @& Item) (n : Nat) (xs : List Item) : List Item := if n == 0 then xs else back x (n - 1) xs
@[noinline] partial def back (x : @& Item) (n : Nat) (xs : List Item) : List Item :=
  if n % 5 == 3 then there x n (x :: xs) else there x n xs
end
@[noinline] def makeThere (i n : Nat) : List Item × Nat :=
  let x := item i; let xs := there x n []; (xs, look x)

/-- The best of a loop: the item lent, or one of the loop's own. -/
@[noinline] def best (x : @& Item) (n : Nat) : Item := Id.run do
  let mut b := x
  for j in [0:n] do
    let y := item (j * 7 % 31)
    if look y > look b then b := y
  return b
@[noinline] def makeBest (i n : Nat) : Item × Nat :=
  let x := item i; let y := best x n; (y, look x)

/-- Given to a function that isn't known. -/
@[noinline] def given {β : Type} (f : Item → β) (x : @& Item) : β := if busy x then f default else f x
@[noinline] def makeGiven {β : Type} (f : Item → β) (i : Nat) : β × Nat :=
  let x := item i; let y := given f x; (y, look x)

/-! By effects: a reference, a promise, an exception. -/

@[noinline] def stored (r : IO.Ref Item) (x : @& Item) : BaseIO Unit := if busy x then pure () else r.set x
@[noinline] def makeStored (r : IO.Ref Item) (i : Nat) : BaseIO Nat := do
  let x := item i; stored r x; return look x

@[noinline] def swapped (r : IO.Ref Item) (x : @& Item) : BaseIO Item := if busy x then r.get else r.swap x
@[noinline] def makeSwapped (r : IO.Ref Item) (i : Nat) : BaseIO (Item × Nat) := do
  let x := item i; let y ← swapped r x; return (y, look x)

@[noinline] def kept (p : IO.Promise Item) (x : @& Item) : BaseIO Unit :=
  if busy x then p.resolve default else p.resolve x
@[noinline] def makeKept (p : IO.Promise Item) (i : Nat) : BaseIO Nat := do
  let x := item i; kept p x; return look x

@[noinline] def thrown (x : @& Item) : EIO Item Unit := if busy x then pure () else throw x
@[noinline] def makeThrown (i : Nat) : EIO Item Nat := do
  let x := item i; thrown x; return look x

@[noinline] def failing (x : @& Item) : StateT Nat (Except Item) Nat := do
  modify (· + 1)
  if (← get) > 1 then throw x
  return x.id
@[noinline] def makeFailing (i : Nat) : StateT Nat (Except Item) Nat := do
  let x := item i
  let n ← failing x
  let m ← failing x
  return n + m + look x

/-! What the type or the address hides. -/

@[noinline] unsafe def castUnsafe (x : @& Item) : NonScalar :=
  if busy x then unsafeCast (default : Item) else unsafeCast x
@[implemented_by castUnsafe, noinline] opaque cast' (x : @& Item) : NonScalar
unsafe def castBackUnsafe (x : NonScalar) : Item := unsafeCast x
@[implemented_by castBackUnsafe, noinline] opaque castBack (x : NonScalar) : Item
@[noinline] def makeCast (i : Nat) : NonScalar × Nat :=
  let x := item i; let y := cast' x; (y, look x)

unsafe def sameUnsafe (x : @& Item) (y : @& Item) : Bool := ptrAddrUnsafe x == ptrAddrUnsafe y
@[implemented_by sameUnsafe, noinline] def same (_ : @& Item) (_ : @& Item) : Bool := true
@[noinline] def makeSame (i : Nat) : Bool × Nat :=
  let x := item i; let y := itself x; (same x y, look x)

unsafe def aloneUnsafe (x : @& Item) : BaseIO Bool := return isExclusiveUnsafe x
@[implemented_by aloneUnsafe, noinline] def alone (_ : @& Item) : BaseIO Bool := return true
/-- Whether only its maker holds the item: before somebody else does, then, and afterwards. -/
@[noinline] def makeAlone (r : IO.Ref Item) (i : Nat) : BaseIO (List Bool × Nat) := do
  let x := item i
  let before ← alone x
  stored r x
  let then_ ← alone x
  r.set default
  return ([before, then_, ← alone x], look x)

@[noinline] unsafe def markedUnsafe (x : @& Item) : BaseIO Item :=
  if busy x then return default else Runtime.markPersistent x
@[implemented_by markedUnsafe, noinline] def marked (x : @& Item) : BaseIO Item := pure x
@[noinline] def makeMarked (i : Nat) : BaseIO (Item × Nat) := do
  let x := item i; let y ← marked x; return (y, look x)

/-! The operations of a monad, a structure that a function makes and lends to others. -/

@[noinline] def twice {m : Type → Type} [Monad m] (act : Nat → m Nat) : Nat → m Nat := fun n => do
  let a ← act n
  let b ← act a
  return a + b
@[noinline] def counting (start : Nat) : Nat → StateT Nat (Except String) Nat :=
  twice fun n => do
    modify (· + start)
    if (← get) > 1000000 then throw "too many"
    return n + start
structure Ops where
  name : String
  run : Nat → Nat
@[noinline] def composed (o : @& Ops) (n : Nat) : Nat → Nat :=
  if (n * 3 + 1) % 7 == 7 || (n * 5 + 2) % 11 == 11 || (n * 7 + 3) % 13 == 13 then id else fun k => o.run (k + n)
@[noinline] def makeComposed (i : Nat) : (Nat → Nat) × Nat :=
  let o : Ops := { name := toString i, run := (· * i) }
  let f := composed o 1
  (f, o.name.length)

/-! What the item holds, and not the item, gets out. -/

@[noinline] def part (x : @& Item) : String × Option (Nat × String) := if busy x then ("", none) else (x.name, x.next)
@[noinline] def makePart (i : Nat) : (String × Option (Nat × String)) × Nat :=
  let x := item i; let p := part x; (p, look x)
/-- One in which another object lies that is lent on. -/
structure Box' where
  item : Item
  n : Nat
@[noinline] def inner (b : @& Box') : Item := if busy b.item then default else b.item
@[noinline] def makeInner (i : Nat) : Item × Nat :=
  let b : Box' := { item := item i, n := i }
  let x := inner b
  (x, look b.item + b.n)
/-- An item changed: a copy, while the one lent stays. -/
@[noinline] def changed (x : @& Item) (n : Nat) : Item := { x with name := x.name ++ toString n }
@[noinline] def makeChanged (i : Nat) : Item × Item × Nat :=
  let x := item i
  let y := changed x 5
  (y, itself x, look x)

/-! Let out by its maker itself, once the function that it was lent to has returned. -/

/-- Reads an item, and is too long to become a part of its caller. -/
@[noinline] def lend (x : @& Item) : Nat := if busy x then 0 else look x

@[noinline] def lentReturned (i : Nat) : Item :=
  let x := item i
  if lend x == 1000000 then default else x
@[noinline] def lentWithin (i : Nat) : Item × Nat :=
  let x := item i
  let n := lend x
  (x, n)
@[noinline] def lentClosure (i : Nat) : (Nat → Item) × Nat :=
  let x := item i
  let n := lend x
  (fun k => if k == n then default else x, n)
@[noinline] def lentGiven (f : Item → Nat → Item) (i : Nat) : Item :=
  let x := item i
  let n := lend x
  f x n
@[noinline] def lentOwned (i : Nat) : Array Item :=
  let x := item i
  let n := lend x
  if n == 1000000 then #[] else #[default].push x
@[noinline] def lentEither (i n : Nat) : Item × Nat :=
  let x := item i
  let y := item (i + 1)
  let (a, b) := (lend x, lend y)
  let z := if n % 2 == 0 then x else y
  let c := lend z
  (z, a + b + c)
@[noinline] def lentLoop (i n : Nat) : Item := Id.run do
  let mut b := item i
  let mut s := 0
  for j in [0:n] do
    let y := item (i + j)
    s := s + lend y + lend b
    if j + 1 == n then b := y
  return if s == 1 then default else b
@[noinline] partial def lentTurn (i n : Nat) (x : Item) : Item :=
  if n == 0 then x
  else
    let y := item (i + 1)
    if lend y == lend x + 1000000 then x else lentTurn (i + 1) (n - 1) y
@[noinline] def lentThrown (i : Nat) : StateT Nat (Except Item) Nat := do
  let x := item i
  modify (· + lend x)
  if (← get) > 0 then throw x
  return lend x
/-- Changed in its own place. -/
@[noinline] def lentChanged (i : Nat) : Item :=
  let x := item (i + 1)
  let n := lend x
  { x with id := i, name := toString i, next := some (i + 1, "after"), code := if n == 0 then 0 else 2 ^ 80 + i }

def times := 200

/-- Lets out one item in each of many calls, and reads them all afterwards. -/
def round (name : String) (make : Nat → BaseIO (Unit → Item)) (is : Nat → Nat := id) : IO Unit := do
  let mut out := #[]
  let mut sum := 0
  for i in [0:times] do
    out := out.push (← make i)
    sum := sum + scrub 30 (i + 1)
  let mut right := 0
  for h : i in [0:out.size] do
    if isItem (is i) (out[i] ()) then right := right + 1
  IO.println s!"{name}: {right} of {times} right{if sum == 0 then "!" else ""}"

/-- The memory of this process's own, in megabytes; 0 where the system has no such file. -/
def memory : IO Nat := do
  let file : System.FilePath := "/proc/self/status"
  unless ← file.pathExists do return 0
  let status ← IO.FS.lines file
  let some line := status.find? (·.startsWith "RssAnon:") | return 0
  return ((line.splitOn " ").filterMap (·.trimAscii.toString.toNat?)).headD 0 / 1024

/-- Makes an item with a text of its own, which must go with it. -/
@[noinline] def large (i : Nat) (text : String) : Nat :=
  let x : Item := { id := i, name := text.push 'x', next := some (i, text.push 'y'), code := 0 }
  look x + (part x).1.length + look x
/-- The same, of which another one is made in its place. -/
@[noinline] def largeChanged (i : Nat) (text : String) : Item :=
  let x : Item := { id := i, name := text.push 'x', next := some (i, text.push 'y'), code := 0 }
  let n := lend x
  { x with name := "", next := none, code := n }

def main : IO Unit := do
  round "returned" fun i => return let (x, _) := makeItself i; fun _ => x
  round "in an object" fun i => return let (x, _) := makeWithin i; fun _ => x
  round "in a function" fun i => return (makeClosure i).1
  round "in a thunk" fun i => return let (t, _) := makeLazily i; fun _ => t.get
  round "in a task" fun i => return let (t, _) := makeLater i; fun _ => t.get
  round "pushed" fun i => return let (xs, _) := makePushed #[] i; fun _ => xs[0]!
  round "written" fun i => return let (xs, _) := makeWritten #[default, default] 1 i; fun _ => xs[1]!
  round "repeated" fun i => return let (xs, _) := makeRepeated i; fun _ => xs[2]!
  round "what an array has not" fun i => return let (x, _) := makeMissing #[default] (5 + i) i; fun _ => x
  round "in a map" fun i => return let (m, _) := makeEntered {} i; fun _ => m[i]!
  round "one of two" (fun i => return let (x, _) := makeEither i i; fun _ => x)
    fun i => if i % 3 == 0 then i else i + 1
  round "handed to and fro" fun i => return let (xs, _) := makeThere i (10 + i % 7); fun _ => xs.getLast!
  round "the best of a loop" (fun i => return let (x, _) := makeBest (i + 100) 5; fun _ => x) (· + 100)
  round "given to a function" fun i => return let (x, _) := makeGiven some i; fun _ => x.get!
  let r ← IO.mkRef default
  round "in a reference" fun i => do let _ ← makeStored r i; let x ← r.get; return fun _ => x
  r.set (item 0)
  round "taken from a reference" (fun i => do let (x, _) ← makeSwapped r i; return fun _ => x) (· - 1)
  round "in a promise" fun i => do
    let p ← IO.Promise.new
    let _ ← makeKept p i
    return fun _ => p.result!.get
  round "thrown" (fun i => do
    match ← (makeThrown (i + 2)).toBaseIO with
    | .ok _ => return fun _ => default
    | .error x => return fun _ => x) (· + 2)
  round "thrown past a state" fun i => return match (makeFailing i).run 0 with
    | .ok _ => fun _ => default
    | .error x => fun _ => x
  round "by another type" fun i => return let (x, _) := makeCast i; fun _ => castBack x
  round "marked as never freed" fun i => do let (x, _) ← makeMarked i; return fun _ => x
  round "in another one" fun i => return let (x, _) := makeInner i; fun _ => x
  round "beside its copy" fun i => return let (_, x, _) := makeChanged i; fun _ => x
  round "lent, then returned" fun i => return let x := lentReturned i; fun _ => x
  round "lent, then in an object" fun i => return let (x, _) := lentWithin i; fun _ => x
  round "lent, then in a function" fun i => return let (f, _) := lentClosure i; fun _ => f 1000000
  round "lent, then given to a function" fun i =>
    return let x := lentGiven (fun x n => if n == 1000000 then default else x) i; fun _ => x
  round "lent, then pushed" fun i => return let xs := lentOwned i; fun _ => xs[1]!
  round "lent, then one of two" (fun i => return let (x, _) := lentEither i i; fun _ => x)
    fun i => if i % 2 == 0 then i else i + 1
  round "lent, then a loop's" (fun i => return let x := lentLoop i 5; fun _ => x) (· + 4)
  round "lent, then a turn's" (fun i => return let x := lentTurn i 5 (item i); fun _ => x) (· + 5)
  round "lent, then thrown" fun i => return match (lentThrown i).run 1 with
    | .ok _ => fun _ => default
    | .error x => fun _ => x
  round "lent, then changed" fun i => return let x := lentChanged i; fun _ => x
  IO.println s!"the same object: {(List.range 5).map fun i => (makeSame i).1}"
  IO.println s!"held once: {← (List.range 3).mapM fun i => return (← makeAlone r i).1}"
  IO.println s!"a copy: {(List.range 3).map fun i => let (x, _, _) := makeChanged i; (x.id, x.name, x.next)}"
  IO.println s!"its parts: {(List.range 3).map fun i => (makePart i).1}"
  IO.println s!"a monad's operations: {(List.range 3).map fun i => match (counting i 5).run 7 with
    | .ok (n, s) => (n, s)
    | .error e => (0, e.length)}"
  IO.println s!"operations of our own: {(List.range 4).map fun i => (makeComposed i).1 10}"
  let (x, _) := makeMissing2 #[] 5 300
  let n := scrub 30 1
  IO.println s!"what an array has not, by default: {isItem 300 x}{if n == 0 then "!" else ""}"
  let text := String.ofList (List.replicate 100000 'z')
  let mut n := 0
  let mut early := 0
  for i in [0:2000] do
    n := n + large i text + (largeChanged i text).code
    if i == 200 then early ← memory
  IO.println s!"2,000 large ones: {n}, the memory stays: {decide ((← memory) < early + 64)}"

#eval main
