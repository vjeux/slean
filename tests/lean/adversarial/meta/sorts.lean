import Lean
/-!
`Array.qsort` and `List.mergeSort` with comparisons that are no orders: not strict, inconsistent, in a circle, always
true. What comes out then follows from the steps alone, and is Lean's (spec 002 FR39). Each is called in three ways that
run other code: written out, in a function that doesn't know the comparison, and by its name. Only the last one runs the
library's own function; for the other two the compiler makes copies.
-/

/-- The relation on the numbers below `n` whose table is the bits of `r`: any there is. -/
def rel (n r a b : Nat) : Bool := r.testBit (a * n + b)
/-- A relation without rhyme or reason. -/
def noise (seed a b : Nat) : Bool :=
  let h := seed.toUInt64 * 6364136223846793005 + a.toUInt64 * 1442695040888963407 + b.toUInt64 * 4354685564936845319
  ((h ^^^ (h >>> 29)) * 0xbf58476d1ce4e5b9) >>> 63 == 1

def relations : List (String × (Nat → Nat → Bool)) := [
  ("<", (· < ·)), ("≤", (· ≤ ·)), (">", (· > ·)), ("halves <", (· / 2 < · / 2)), ("halves ≤", (· / 2 ≤ · / 2)),
  ("thirds <", (· / 3 < · / 3)), ("always", fun _ _ => true), ("never", fun _ _ => false),
  ("the next one", fun a b => (a + 1) % 6 == b), ("in a circle", fun a b => (b + 6 - a) % 6 < 3),
  ("by the first alone", fun a _ => a % 2 == 0), ("by the second alone", fun _ b => b % 3 == 0),
  ("noise", noise 1), ("other noise", noise 2)]

-- the ways to call them
@[noinline, nospecialize] def qsortOf {α : Type} (lt : α → α → Bool) (xs : List α) : List α := (xs.toArray.qsort lt).toList
@[noinline, nospecialize] def mergeSortOf {α : Type} (le : α → α → Bool) (xs : List α) : List α := xs.mergeSort le
/-- The library's two (`Unit` for the type, which is erased). `List.mergeSort` itself has no code since 4.37.0, only what the compiler puts for
it. -/
structure Library where
  qsort : Unit → Array Nat → (Nat → Nat → Bool) → Nat → Nat → Array Nat
  mergeSort : Unit → List Nat → (Nat → Nat → Bool) → List Nat
unsafe def library : Lean.CoreM Library := do
  let the {α : Type} (f : Lean.Name) : Lean.CoreM α := do Lean.ofExcept ((← Lean.getEnv).evalConst α {} f)
  return { qsort := ← the ``Array.qsort, mergeSort := ← the `List.MergeSort.Internal.mergeSortTR₂ }

-- the same by their definitions, in steps that the kernel can follow
def swap (as : List Nat) (i j : Nat) : List Nat := (as.set i (as.getD j 0)).set j (as.getD i 0)
def partitioned (lt : Nat → Nat → Bool) (as : List Nat) (lo hi : Nat) : Nat × List Nat :=
  let mid := (lo + hi) / 2
  let as := if lt (as.getD mid 0) (as.getD lo 0) then swap as lo mid else as
  let as := if lt (as.getD hi 0) (as.getD lo 0) then swap as lo hi else as
  let as := if lt (as.getD mid 0) (as.getD hi 0) then swap as mid hi else as
  let pivot := as.getD hi 0
  let (i, as) := ((List.range hi).drop lo).foldl (init := (lo, as)) fun (i, as) k =>
    if lt (as.getD k 0) pivot then (i + 1, swap as i k) else (i, as)
  (i, swap as i hi)
def quick (lt : Nat → Nat → Bool) : Nat → List Nat → Nat → Nat → List Nat
  | 0, as, _, _ => as
  | fuel + 1, as, lo, hi =>
    if lo < hi then
      let (mid, as) := partitioned lt as lo hi
      if mid ≥ hi then as else quick lt fuel (quick lt fuel as lo mid) (mid + 1) hi
    else as
def merged (le : Nat → Nat → Bool) : Nat → List Nat → List Nat → List Nat
  | fuel + 1, x :: xs, y :: ys => if le x y then x :: merged le fuel xs (y :: ys) else y :: merged le fuel (x :: xs) ys
  | _, [], ys => ys
  | _, xs, _ => xs
def mergeOf (le : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | fuel + 1, x :: y :: xs =>
    let half := (xs.length + 3) / 2
    merged le (xs.length + 2) (mergeOf le fuel ((x :: y :: xs).take half)) (mergeOf le fuel ((x :: y :: xs).drop half))
  | _, xs => xs
def quickAll (lt : Nat → Nat → Bool) (xs : List Nat) : List Nat := quick lt xs.length xs 0 (xs.length - 1)
def mergeAll (le : Nat → Nat → Bool) (xs : List Nat) : List Nat := mergeOf le xs.length xs

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i
def six := orders [0, 1, 2, 3, 4, 5]
/-- One number for many lists. -/
def digest (ls : List (List Nat)) : Nat := ls.foldl (fun h l => l.foldl (fun h x => (h * 31 + x + 1) % 1000000007) (h + 7)) 1

/-- Whether each way to call gives what the definition says, and all of it as one number. -/
def told (sort : List Nat → List Nat) (ways : List (List Nat → List Nat)) (xss : List (List Nat)) : Nat × List Bool :=
  let right := xss.map sort
  (digest right, ways.map fun way => xss.map way == right)
def quickWays (lib : Library) (lt : Nat → Nat → Bool) : List (List Nat → List Nat) :=
  [fun xs => (xs.toArray.qsort lt).toList, fun xs => (xs.toArray.qsort lt 0 100).toList, qsortOf lt,
   fun xs => (lib.qsort () xs.toArray lt 0 (xs.length - 1)).toList, fun xs => (lib.qsort () xs.toArray lt 0 100).toList]
def mergeWays (lib : Library) (le : Nat → Nat → Bool) : List (List Nat → List Nat) :=
  [fun xs => xs.mergeSort le, mergeSortOf le, fun xs => lib.mergeSort () xs le]

-- every order of six elements
#eval show Lean.CoreM Unit from do
  let lib ← library
  for (name, lt) in relations do
    IO.println s!"{name}: qsort {told (quickAll lt) (quickWays lib lt) six}, mergeSort {told (mergeAll lt) (mergeWays lib lt) six}"

-- every relation on three elements and on four
#eval told id [] <| (List.range 512).map fun r => quickAll (rel 3 r) [0, 1, 2]
#eval return let lib := ← library; (List.range 65536).foldl (init := (0, 0, true)) fun (q, m, same) r =>
  let lt := rel 4 r
  let (a, b) := (quickAll lt [0, 1, 2, 3], mergeAll lt [0, 1, 2, 3])
  let all := (quickWays lib lt).all (· [0, 1, 2, 3] == a) && (mergeWays lib lt).all (· [0, 1, 2, 3] == b)
  (digest [[q], a], digest [[m], b], same && all)

-- longer ones, about every third number there twice or more, and a part of an array
def numbers (n : Nat) : List Nat := (List.range n).map fun i => (i * 7919 + n) % (n * 2 / 3 + 1)
#eval return let lib := ← library; (List.range 90).foldl (init := (0, 0, true)) fun (q, m, same) n =>
  let lt := noise n
  let (a, b) := (quickAll lt (numbers n), mergeAll lt (numbers n))
  (digest [[q], a], digest [[m], b],
    same && (quickWays lib lt).all (· (numbers n) == a) && (mergeWays lib lt).all (· (numbers n) == b))
#eval return let lib := ← library; digest <| (List.range 12).flatMap fun lo => (List.range 14).map fun hi =>
  (lib.qsort () (numbers 11).toArray (noise 4) lo hi).toList
#eval return let lib := ← library; digest <| [2 ^ 64, 2 ^ 70].flatMap fun big => (List.range 12).map fun k =>
  (lib.qsort () (numbers 11).toArray (noise k) k big).toList ++ (lib.qsort () (numbers 11).toArray (noise k) big k).toList
#eval digest <| (List.range 12).flatMap fun lo => (List.range 14).map fun hi => ((numbers 11).toArray.qsort (· / 2 < · / 2) lo hi).toList

-- what the kernel says of the definition, and what the compiled sorts say
set_option maxRecDepth 20000
def someOrders := (List.range 72).map fun i => six.getD (i * 10) []
theorem quick_by_definition : digest (someOrders.map (quickAll (· / 2 < · / 2))) = 790201064 := by decide +kernel
theorem quick_compiled : digest (someOrders.map (qsortOf (· / 2 < · / 2))) = 790201064 := by native_decide
theorem circle_by_definition : digest (someOrders.map (quickAll fun a b => (b + 6 - a) % 6 < 3)) = 533275893 := by decide +kernel
theorem circle_compiled : digest (someOrders.map (qsortOf fun a b => (b + 6 - a) % 6 < 3)) = 533275893 := by native_decide
theorem merge_by_definition : digest (someOrders.map (mergeAll (· / 2 < · / 2))) = 423171105 := by decide +kernel
theorem merge_compiled : digest (someOrders.map (mergeSortOf (· / 2 < · / 2))) = 423171105 := by native_decide
