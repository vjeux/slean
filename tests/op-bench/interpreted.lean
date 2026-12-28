/-!
What Lean's interpreter takes for each kind of step, timed by `cargo xtask op-bench` in stock Lean and in slean (spec 004 FR84): by `lean --run`, slean without its
just-in-time compiler. That's how the code of tactics, linters and macros runs until it has run some thousand times, and most of it never does. Each operation is a hundred
turns of a loop that counts down a `Nat` and takes the step; `counting` is the loop alone.
-/
structure S where
  a : Nat
  b : Nat
structure U where
  o : Nat
  u : UInt64
inductive T where | a | b | c | d (n : Nat) | e (n : Nat)

@[noinline] partial def counting (n acc : Nat) : Nat := if n == 0 then acc else counting (n - 1) acc
@[noinline] partial def nats (n acc : Nat) : Nat := if n == 0 then acc else nats (n - 1) ((((acc + 3) + n) - 2) + n)
@[noinline] partial def ints (n : Nat) (acc : Int) : Int := if n == 0 then acc else ints (n - 1) ((((acc + 3) - 5) + 7) - 2)
@[noinline] partial def compares (n k acc : Nat) : Nat := if n == 0 then acc else compares (n - 1) k (if n < k then acc + 1 else if n ≤ 50 then acc else acc + 2)
@[noinline] partial def words8 (n : Nat) (acc x : UInt8) : UInt8 := if n == 0 then acc else words8 (n - 1) ((((acc + x) ^^^ x) * x) - x) x
@[noinline] partial def words32 (n : Nat) (acc x : UInt32) : UInt32 := if n == 0 then acc else words32 (n - 1) ((((acc + x) ^^^ x) * x) - x) x
@[noinline] partial def words64 (n : Nat) (acc x : UInt64) : UInt64 := if n == 0 then acc else words64 (n - 1) ((((acc + x) ^^^ x) * x) - x) x
@[noinline] partial def sizes (n : Nat) (acc x : USize) : USize := if n == 0 then acc else sizes (n - 1) (if acc < x then ((acc + x) >>> 1) &&& x else acc - x) x
@[noinline] partial def floats (n : Nat) (acc x : Float) : Float := if n == 0 then acc else floats (n - 1) ((((acc + x) - 1) * x) / x) x
@[noinline] def callee (x : Nat) : Nat := x
@[noinline] partial def calls (n acc : Nat) : Nat := if n == 0 then acc else calls (n - 1) (callee (callee (callee (callee acc))))
@[noinline] partial def natives (n : Nat) (s t : String) (acc : Nat) : Nat := if n == 0 then acc else natives (n - 1) s t (if s == t then acc else acc + s.length)
@[noinline] partial def fields (n : Nat) (s t : S) (x y : Nat) : Nat := if n == 0 then x + y else fields (n - 1) t s s.a s.b
@[noinline] partial def scalarField (n : Nat) (s : U) (acc : UInt64) : UInt64 := if n == 0 then acc else scalarField (n - 1) s s.u
@[noinline] partial def cases (n : Nat) (t : T) (acc : Nat) : Nat :=
  if n == 0 then acc else match t with
  | .a => cases (n - 1) .b acc
  | .b => cases (n - 1) .c acc
  | .c => cases (n - 1) .a acc
  | .d k => cases (n - 1) .b k
  | .e k => cases (n - 1) .c k
@[noinline] partial def made (n : Nat) (s : S) : S := if n == 0 then s else made (n - 1) ⟨n, s.a⟩
@[noinline] partial def changed (n : Nat) (s : S) : S := if n == 0 then s else changed (n - 1) { s with a := s.b, b := n }
@[noinline] partial def reads (n : Nat) (xs : Array Nat) (acc : Nat) : Nat := if n == 0 then acc else reads (n - 1) xs (xs[n]! + xs.size)
@[noinline] partial def writes (n : Nat) (xs : Array Nat) : Array Nat := if n == 0 then xs else writes (n - 1) (xs.set! n n)
@[noinline] partial def pushes (n : Nat) (xs : Array Nat) : Array Nat := if n == 0 then xs else pushes (n - 1) (xs.push n)
@[noinline] def goesThrough (xs : Array Nat) : Nat := Id.run do
  let mut k := 0
  for x in xs do k := x
  return k
@[noinline] def folded (xs : Array Nat) : Nat := xs.foldl (fun a x => if x == 7 then a + 1 else a) 0
@[noinline] def mapped (xs : Array Nat) : Nat := (xs.map fun x => x + 1).size
@[noinline] def found (xs : Array Nat) (y : Nat) : Nat := if xs.any (· == y) then 1 else 2
@[noinline] def bytes (xs : ByteArray) : Nat := Id.run do
  let mut k : UInt8 := 0
  for x in xs do k := k ^^^ x
  return k.toNat
@[noinline] partial def closures (n : Nat) (f : Nat → Nat) (acc : Nat) : Nat := if n == 0 then acc else closures (n - 1) f (f acc)
@[noinline] partial def makesClosures (n : Nat) (f : Nat → Nat) : Nat → Nat := if n == 0 then f else makesClosures (n - 1) fun _ => callee n
@[noinline] partial def joins (n x y acc : Nat) : Nat :=
  if n == 0 then acc else
    let z := if x == y then n else if x == n then y else x
    joins (n - 1) x y (if z == 3 then acc else z)
@[noinline] partial def lists (xs : List Nat) (acc : Nat) : Nat := match xs with
  | [] => acc
  | x :: xs => lists xs (if x == 7 then acc else x)
@[noinline] partial def cell {σ : Type} (n : Nat) (r : ST.Ref σ Nat) : ST σ Nat := if n == 0 then r.get else do r.modify (· + 1); cell (n - 1) r

/-- Times the operation `name`, whose `i`th call is `f i`: prints the sum of its first 20 results, which every Lean gives, and the fewest hundredths of a nanosecond that a
call took in seven rounds. With `OP_BENCH_ONLY` set, only the operations it names (separated by `;`) are timed. -/
def op (name : String) (f : Nat → Nat) : IO Unit := do
  if let some only ← IO.getEnv "OP_BENCH_ONLY" then
    unless (only.splitOn ";").contains name do return
  let mut check := 0
  for i in [0:20] do check := check + f i
  let mut best := 0
  let mut s := 0
  for round in [0:7] do
    let t0 ← IO.monoNanosNow
    for i in [0:200] do s := s + f i
    let t := (← IO.monoNanosNow) - t0
    if round == 0 || t < best then best := t
  if s == 1 then IO.println ""
  IO.println s!"{name}\t{check}\t{best * 100 / 200}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let xs := (Array.range 101).map (· % 10)
  let bs := ByteArray.mk (xs.map Nat.toUInt8)
  let list := xs.toList
  op "step: counting" fun i => counting 100 i
  op "step: `Nat`, 4 sums" fun i => nats 100 i
  op "step: `Int`, 4 sums" fun i => (ints 100 i).toNat
  op "step: `Nat`, comparisons" fun i => compares 100 70 i
  op "step: `UInt8`, 4 operations" fun i => (words8 100 i.toUInt8 3).toNat
  op "step: `UInt32`, 4 operations" fun i => (words32 100 i.toUInt32 3).toNat
  op "step: `UInt64`, 4 operations" fun i => (words64 100 i.toUInt64 3).toNat
  op "step: `USize`, 4 operations" fun i => (sizes 100 i.toUSize 1000).toNat
  op "step: `Float`, 4 operations" fun i => (floats 100 i.toFloat 3).toUInt64.toNat
  op "step: 4 calls of an interpreted function" fun i => calls 100 i
  op "step: calls of compiled functions" fun i => natives 100 "abc" "abd" i
  op "step: fields of structures" fun i => fields 100 ⟨i, 4⟩ ⟨3, i⟩ 1 2
  op "step: a scalar field" fun i => (scalarField 100 ⟨i, 4⟩ 1).toNat
  op "step: match" fun i => cases 100 .a i
  op "step: a new structure" fun i => (made 100 ⟨i, 4⟩).b
  op "step: a structure changed" fun i => (changed 100 ⟨i, 4⟩).a + i
  op "step: xs[i]!, size" fun i => reads 100 xs i + i
  op "step: set!" fun i => (writes 100 (xs.push i)).size
  op "step: push" fun i => (pushes 100 #[i]).size
  op "step: for x in xs" fun i => goesThrough xs + i
  op "step: foldl" fun i => folded xs + i
  op "step: map" fun i => mapped xs + i
  op "step: any" fun i => found xs (i + 10) + i
  op "step: for b in bytes" fun i => bytes bs + i
  op "step: calls of a closure" fun i => closures 100 (fun x => x + i) 1
  op "step: new closures" fun i => makesClosures 100 id i
  op "step: join points" fun i => joins 100 5 i 1
  op "step: a list" fun i => lists list i
  op "step: a reference" fun i => runST fun _ => do cell 100 (← ST.mkRef i)
