import Std.Data.HashMap
import Std.Data.TreeMap
import Std.Data.HashSet

/-!
What programs do with lists, arrays, maps, numbers, monads, structures and terms, one operation a line,
timed by `cargo xtask op-bench` in stock Lean's build and in slean's, compiled and with `lean --run`
(spec 004 FR84).
-/
open Std

/-- Times the operation `name`, whose `i`th call is `f i`: prints the sum of its first 200 results, which
every build of this program gives, and the fewest hundredths of a nanosecond a call took in seven rounds.
With `OP_BENCH_ONLY` set, only the operations it names (separated by `;`) are timed; with `OP_BENCH_COUNT`
too, they are run that many times instead: for a profiler. -/
def op (name : String) (f : Nat → Nat) : IO Unit := do
  if let some only ← IO.getEnv "OP_BENCH_ONLY" then
    unless (only.splitOn ";").contains name do return
    if let some n := (← IO.getEnv "OP_BENCH_COUNT").bind String.toNat? then
      let mut s := 0
      for i in [0:n] do s := s + f i
      IO.println s!"{name}\t{s}\t0"
      return
  let t0 ← IO.monoNanosNow
  let mut check := 0
  for i in [0:200] do check := check + f i
  -- a round is 20 ms, 20 calls at least
  let n := min 20000 (max 20 (20000000 * 200 / max 1 ((← IO.monoNanosNow) - t0)))
  let mut best := 0
  let mut s := 0
  for round in [0:8] do
    let t0 ← IO.monoNanosNow
    for i in [0:n] do s := s + f i
    let t := (← IO.monoNanosNow) - t0
    -- (the first round compiles)
    if round == 1 || (round > 1 && t < best) then best := t
  if s == 1 then IO.println ""
  IO.println s!"{name}\t{check}\t{best * 100 / n}"
  (← IO.getStdout).flush

@[noinline] def numbered (t : Array Nat × Array Nat) (k : Nat) : Array Nat × Array Nat := (t.1.push k, t.2.push t.1.size)
@[noinline] def lettered (t : String × Nat) (c : Char) : String × Nat := (t.1.push c, t.2 + t.1.length)
@[noinline] def mkL (n k : Nat) : List Nat := (List.range n).map fun i => i * 7919 % 1009 + k
@[noinline] def mkA (n k : Nat) : Array Nat := (Array.range n).map fun i => i * 7919 % 1009 + k
@[noinline] def len {α : Type} (l : List α) : Nat := l.length
@[noinline] def size {α : Type} (l : Array α) : Nat := l.size
@[noinline] def mkM (n k : Nat) : HashMap Nat Nat := (List.range n).foldl (fun m i => m.insert (i * 7919 % 1009 + k) i) {}
@[noinline] def mkSM (n k : Nat) : HashMap String Nat := (List.range n).foldl (fun m i => m.insert (toString (i * 7919 % 1009 + k)) i) {}
@[noinline] def mkT (n k : Nat) : TreeMap Nat Nat := (List.range n).foldl (fun m i => m.insert (i * 7919 % 1009 + k) i) {}
@[noinline] def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
structure P where
  name : String
  age : Nat
  tags : List String
deriving Repr, BEq, Hashable, Ord
@[noinline] def mkP (k : Nat) : P := { name := s!"n{k}", age := k, tags := ["a", s!"t{k % 3}"] }
inductive E where
  | num (n : Int) | var (s : String) | add (a b : E) | mul (a b : E)
deriving Repr, BEq
@[noinline] def mkE : Nat → E
  | 0 => .num 3
  | n + 1 => if n % 2 == 0 then .add (mkE n) (.mul (.var "x") (.num n)) else .mul (mkE n) (.num (-2))
def E.eval (x : Int) : E → Int
  | .num n => n | .var _ => x | .add a b => a.eval x + b.eval x | .mul a b => (a.eval x * b.eval x) % 1000003
def E.simp : E → E
  | .add a b => match a.simp, b.simp with | .num m, .num n => .num (m + n) | .num 0, b => b | a, .num 0 => a | a, b => .add a b
  | .mul a b => match a.simp, b.simp with | .num m, .num n => .num (m * n) | .num 0, _ => .num 0 | .num 1, b => b | a, b => .mul a b
  | e => e
def text : String := String.join ((List.range 40).map fun i => s!"word{i % 13} and {i * 31 % 17} more ")
def main : IO Unit := do
  let l := mkL 100 0; let l2 := mkL 100 1; let a := mkA 100 0; let sorted := Array.range 100
  let fa := a.map Nat.toFloat; let m := mkM 100 0; let sm := mkSM 100 0; let t := mkT 100 0
  let p := mkP 5; let p2 := mkP 6; let e := mkE 12; let text := text
  op "list: xs ++ [x]" fun i => len (l ++ [i])
  op "list: x :: xs, reverse" fun i => len (i :: l).reverse
  op "list: map" fun i => len (l.map (· + i))
  op "list: map, own cells" fun i => len ((mkL 100 i).map (· + 1))
  op "list: filter" fun i => len (l.filter (· % 2 == i % 2))
  op "list: foldl" fun i => l.foldl (· + ·) i
  op "list: foldr" fun i => l.foldr (· + ·) i
  op "list: length" fun i => len l + i
  op "list: range" fun i => len (List.range (100 + i % 2))
  op "list: zip" fun i => len (l.zip (i :: l))
  op "list: flatMap" fun i => len (l.flatMap fun x => [x, i])
  op "list: mergeSort" fun i => len ((i :: l).mergeSort (· ≤ ·))
  op "list: contains" fun i => if l.contains (2000 + i) then 1 else 0
  op "list: find?" fun i => (l.find? (· == 2000 + i)).getD 1
  op "list: l[i]?" fun i => (l[i % 100]?).getD 1
  op "list: take, drop" fun i => len (l.take (50 + i % 2)) + len (l.drop (50 + i % 2))
  op "list: ==" fun i => if l == (if i % 2 == 0 then l else l2) then 1 else 0
  op "list: all, any" fun i => if l.all (· < 3000 + i) && !l.any (· == 5000 + i) then 1 else 0
  op "list: toString" fun i => (toString l).length + i
  op "list: eraseDups" fun i => len (i :: l).eraseDups
  op "list: partition" fun i => len (l.partition (· % 2 == i % 2)).1
  op "list: groupBy" fun i => len (l.splitBy fun a b => a % 2 == (b + i) % 2)
  op "list: toArray, toList" fun i => len l.toArray.toList + i
  op "array: push 100" fun i => Id.run do let mut a := #[]; for j in [0:100] do { a := a.push (i + j) }; return size a
  op "array: map" fun i => size (a.map (· + i))
  op "array: filter" fun i => size (a.filter (· % 2 == i % 2))
  op "array: foldl" fun i => a.foldl (· + ·) i
  op "array: for, a[i]!" fun i => Id.run do let mut s := i; for j in [0:100] do { s := s + a[j]! }; return s
  op "array: for x in a" fun i => Id.run do let mut s := i; for x in a do { s := s + x }; return s
  op "array: set in a loop" fun i => Id.run do let mut b := a; for j in [0:100] do { b := b.set! j (i + j) }; return size b
  op "array: set in a row" fun i => Id.run do let mut g := #[mkA 100 i, mkA 100 7]; for j in [0:100] do { g := g.set! (j % 2) (g[j % 2]!.set! j i) }; return size g
  op "array: set in a short row" fun i => Id.run do let mut g := #[mkA 3 i, mkA 3 7]; for j in [0:100] do { g := g.set! (j % 2) (g[j % 2]!.set! (j % 3) i) }; return size g
  op "array: a table with sizes" fun i => Id.run do let mut t := (#[], #[]); for j in [0:100] do { t := numbered t (i + j) }; return size t.1 + size t.2
  op "array: ++" fun i => size (a ++ #[i] ++ a)
  op "array: qsort" fun i => size (a.qsort (· < ·)) + i
  op "array: contains" fun i => if a.contains (2000 + i) then 1 else 0
  op "array: extract" fun i => size (a.extract 10 (60 + i % 2))
  op "array: binary search" fun i => if (sorted.binSearch (i % 100) (· < ·)).isSome then 1 else 0
  op "array: reverse" fun i => size a.reverse + i
  op "array: zip" fun i => size (a.zip a) + i
  op "array: insertIdx, eraseIdx" fun i => size ((a.insertIdx! 50 i).eraseIdx! 20)
  op "array: toString" fun i => (toString a).length + i
  op "array: of floats, sum" fun i => (fa.foldl (· + ·) 0).toUInt64.toNat + i
  op "hash map: 100 inserts" fun i => (mkM 100 i).size
  op "hash map: 100 lookups" fun i => l.foldl (fun s x => s + (m.getD (x + i % 2) 1)) 0
  op "hash map: insert, erase" fun i => ((m.insert (5000 + i) 1).erase (i % 1009)).size
  op "hash map: fold" fun i => m.fold (fun s k v => s + k * v) i
  op "hash map: modify, own" fun i => ((mkM 20 i).modify i (· + 1)).size
  op "hash map: strings, 100 inserts" fun i => (mkSM 100 i).size
  op "hash map: strings, lookup" fun i => if sm.contains (toString (i % 1009)) then 1 else 0
  op "hash map: toList" fun i => len m.toList + i
  op "hash set: 100 inserts" fun i => (l.foldl (fun (s : HashSet Nat) x => s.insert (x + i)) {}).size
  op "tree map: 100 inserts" fun i => (mkT 100 i).size
  op "tree map: 100 lookups" fun i => l.foldl (fun s x => s + (t.getD (x + i % 2) 1)) 0
  op "tree map: insert, erase" fun i => ((t.insert (5000 + i) 1).erase (i % 1009)).size
  op "tree map: foldl" fun i => t.foldl (fun s k v => s + k * v) i
  op "tree map: min, max" fun i => (t.minKey?.getD 0) + (t.maxKey?.getD 0) + i
  op "numbers: fib 15" fun i => fib (15 + i % 2)
  op "numbers: sum of squares" fun i => Id.run do let mut s := i; for j in [0:100] do { s := s + j * j }; return s
  op "numbers: gcd, mod, div" fun i => Id.run do let mut s := i; for j in [1:50] do { s := s + Nat.gcd (i + 840) j + (i + 1000) % j + (i + 1000) / j }; return s
  op "numbers: 2 ^ 100 products" fun i => ((2 ^ 100 + i) * (3 ^ 70 + i)) % 1000003
  op "numbers: Int sums" fun i => Id.run do let mut s : Int := i; for j in [0:100] do { s := s - j * 2 }; return s.toNat
  op "numbers: UInt64 mixing" fun i => Id.run do let mut s : UInt64 := i.toUInt64; for _ in [0:100] do { s := (s * (6364136223846793005 : UInt64) + (1442695040888963407 : UInt64)) ^^^ (s >>> 13) }; return s.toNat % 7
  op "numbers: Float sums" fun i => Id.run do let mut s : Float := i.toFloat; for j in [0:100] do { s := s * 0.99 + j.toFloat }; return s.toUInt64.toNat
  op "numbers: toString, toNat" fun i => ((toString (i * 7919)).toNat?).getD 0
  op "numbers: decide, min, max" fun i => Id.run do let mut s := 0; for j in [0:100] do { s := max s (min (i + j) 50) }; return s
  op "option chain" fun i => ((l.head?.bind fun x => if x > i then some x else none).map (· + 1)).getD i
  op "except chain" fun i => match (do let x ← (if i % 2 == 0 then .ok 1 else .error "odd" : Except String Nat); return x + 1) with | .ok x => x | .error e => e.length
  op "state monad" fun i => ((do for j in [0:50] do { modify (· + j) } : StateM Nat Unit).run i).2
  op "exceptions in StateT" fun i => match (StateT.run (do for j in [0:50] do { if j == 49 && i == 7 then throw "x"; modify (· + j) } : StateT Nat (Except String) Unit) i) with | .ok (_, s) => s | .error _ => 0
  op "structure: update" fun i => ({ p with age := i }).age + p.tags.length
  op "structure: ==, hash" fun i => (if p == (if i % 2 == 0 then p else p2) then 1 else 0) + (hash p).toNat % 2
  op "structure: repr" fun i => (reprStr p).length + i
  op "structure: compare" fun i => if (compare p p2).isLE then i else 0
  op "terms: eval" fun i => (e.eval i).toNat
  op "terms: simp" fun i => if e.simp == e then 1 else i
  op "terms: repr" fun i => (reprStr e).length + i
  op "closures: compose 10" fun i => ((List.range 10).foldl (fun f j => fun x => f x + j) id) i
  op "string: push, length" fun i => Id.run do let mut t := ("", i); for _ in [0:100] do { t := lettered t 'x' }; return t.1.length + t.2
  op "string builder" fun i => (l.foldl (fun s x => s ++ toString x ++ ",") "").length + i
  op "words of a text" fun i => (((text.splitOn " ").map String.length).foldl (· + ·) i)
  op "word counts" fun i => ((text.splitOn " ").foldl (fun (m : HashMap String Nat) w => m.insert w (m.getD w 0 + 1)) {}).size + i
