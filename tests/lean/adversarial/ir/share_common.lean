import Std.Data.HashMap
import Std.Data.HashSet
/-!
Adversarial IR test (spec 006 FR16, spec 010 FR40): `ShareCommon.shareCommon'` on graphs of a hundred thousand
objects. The runtime finds equal objects by a hash and a comparison of their bytes. One that leaves a field
out would give two different values one object; one that reads what is no part of the value would give two
equal ones two. Each result must be the value it was made of, and have as many objects of each kind as stock
Lean's.
-/

/-- A field of every kind that an object holds: objects, scalars of each size, and what `shareCommon'` leaves
as it is (closures and references). -/
inductive Term where
  | var (i : Nat)
  | flag (b : Bool) (n : UInt8)
  | half (a : UInt16) (b : UInt32) (c : UInt16)
  | word (w : UInt64) (t : Term)
  | real (x : Float) (y : Float32)
  | big (n : Nat) (i : Int)
  | text (s : String) (t : Term)
  | app (f a : Term)
  | args (as : Array Term)
  | many (a b c d e f g h i : Term) (s : UInt8)
  | data (b : ByteArray) (f : FloatArray)
  | name (n : Lean.Name)
  | opt (o : Option (Term × Term)) (l : List Nat)
  deriving Inhabited

/-- A generator of numbers, the same everywhere. -/
abbrev Gen := StateM UInt64
def next (n : Nat) : Gen Nat := do
  modify fun s => (s * 6364136223846793005 + 1442695040888963407)
  return ((← get) >>> 33).toNat % n

/-- A term over the terms made before it, near ones first: the graph shares, and has equal parts that are
different objects. `few` limits the values, so that equal ones are common. -/
def one (made : Array Term) (few : Nat) : Gen Term := do
  let earlier : Gen Term := do
    let back := (← next 40) + 1
    return made.getD (made.size - back) (.var 0)
  match ← next 16 with
  | 0 => return .var (← next few)
  | 1 => return .flag ((← next 2) == 0) (← next few).toUInt8
  | 2 => return .half (← next few).toUInt16 (← next few).toUInt32 (← next few).toUInt16
  | 3 => return .word ((← next few).toUInt64 <<< 40) (← earlier)
  | 4 => return .real ((← next few).toFloat - 1.0) (0.0 / (← next 2).toFloat32)
  | 5 => return .big (2 ^ 64 + (← next few)) (-(2 ^ 70 : Int) - (← next few))
  | 6 => return .text (String.ofList (List.replicate (← next few) 'é')) (← earlier)
  | 7 => return .args (← (Array.range (← next 6)).mapM fun _ => earlier)
  | 8 =>
    let a ← earlier; let b ← earlier; let c ← earlier
    return .many a b c a b c a b (← earlier) (← next few).toUInt8
  | 9 => return .data ⟨(Array.range (← next few)).map (·.toUInt8)⟩ ⟨#[(← next few).toFloat]⟩
  | 10 => return .name (.num (.str .anonymous (toString (← next few))) (← next few))
  | 11 => return .opt (some (← earlier, ← earlier)) (List.range (← next few))
  | 12 => return .opt none [← next few]
  | _ => return .app (← earlier) (← earlier)

def graph (size few seed : Nat) : Array Term := Id.run do
  let mut made := #[]
  let mut s := seed.toUInt64
  for _ in [0:size] do
    let (t, s') := (one made few).run s
    made := made.push t
    s := s'
  return made

/-! The objects of a graph, by their addresses. -/

unsafe def addressUnsafe {α : Type} (a : α) : USize := ptrAddrUnsafe a
@[implemented_by addressUnsafe] def address {α : Type} (_ : α) : USize := 0

structure Count where
  seen : Std.HashSet USize := {}
  terms : Nat := 0
  arrays : Nat := 0
  others : Nat := 0

/-- Whether `a` is met for the first time. -/
@[noinline] def first {α : Type} (a : α) : StateM Count Bool := modifyGet fun c =>
  let at_ := address a
  if c.seen.contains at_ then (false, c) else (true, { c with seen := c.seen.insert at_ })

partial def count (t : Term) : StateM Count Unit := do
  unless ← first t do return
  modify fun c => { c with terms := c.terms + 1 }
  let other {α : Type} (a : α) : StateM Count Unit := do
    if ← first a then modify fun c => { c with others := c.others + 1 }
  match t with
  | .word _ t => count t
  | .big n i => other n; other i
  | .text s t => other s; count t
  | .app f a => count f; count a
  | .args as =>
    if ← first as then
      modify fun c => { c with arrays := c.arrays + 1 }
      as.forM count
  | .many a b c d e f g h i _ => [a, b, c, d, e, f, g, h, i].forM count
  | .data b f => other b; other f
  | .name n => other n
  | .opt (some p) l => other p; count p.1; count p.2; unless l.isEmpty do other l
  | .opt none l => unless l.isEmpty do other l
  | .var _ | .flag .. | .half .. | .real .. => return

/-- A number for the value of each term of a graph, whatever objects it is made of. Each object's is taken
once, by its address: as a tree a term of the graph may be too large to walk. -/
abbrev Codes := StateM (Std.HashMap USize UInt64)

partial def code (t : Term) : Codes UInt64 := do
  let at_ := address t
  if let some c := (← get)[at_]? then return c
  let all (h : UInt64) (ts : List Term) : Codes UInt64 := ts.foldlM (fun h t => return mixHash h (← code t)) h
  let c ← match t with
    | .var i => pure (mixHash 1 (hash i))
    | .flag b n => pure (mixHash 2 (mixHash (hash b) (hash n)))
    | .half a b c => pure (mixHash 3 (mixHash (hash a) (mixHash (hash b) (hash c))))
    | .word w t => all (mixHash 4 w) [t]
    | .real x y => pure (mixHash 5 (mixHash x.toBits y.toBits.toUInt64))
    | .big n i => pure (mixHash 6 (mixHash (hash n) (hash i)))
    | .text s t => all (mixHash 7 (hash s)) [t]
    | .app f a => all 8 [f, a]
    | .args as => all 9 as.toList
    | .many a b c d e f g h i s => all (mixHash 10 (hash s)) [a, b, c, d, e, f, g, h, i]
    | .data b f => pure (mixHash (hash b.data) (f.data.foldl (fun h x => mixHash h x.toBits) 11))
    | .name n => pure (mixHash 12 (hash n))
    | .opt none l => pure (mixHash 13 (hash l))
    | .opt (some (a, b)) l => all (mixHash 14 (hash l)) [a, b]
  modify (·.insert at_ c)
  return c

def codes (ts : Array Term) : Array UInt64 := (ts.mapM code).run' {} |>.run

def shape (ts : Array Term) : String :=
  let ((), c) := (ts.forM count).run {}
  s!"{c.terms} terms, {c.arrays} arrays, {c.others} others"

@[noinline] def share (ts : Array Term) : Array Term := ShareCommon.shareCommon' ts

def main : IO Unit := do
  for (size, few, seed) in [(100000, 3, 1), (100000, 40, 2), (30000, 1000, 3), (1000, 2, 4)] do
    let ts := graph size few seed
    let before := shape ts
    let values := codes ts
    let shared := share ts
    IO.println s!"{size} of {few}: {before}"
    IO.println s!"  shared: {shape shared}, equal: {codes shared == values}, the argument: {shape ts == before}"
    let again := share shared
    IO.println s!"  shared again: {shape again}, equal: {codes again == values}"

#eval main
