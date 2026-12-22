/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23): loops and their state. A `for`/`while` loop in a
`do` block carries its mutable variables as nested pairs, and compiled code unpacks them, keeps them
in registers, splits the loop from its entry, moves what does not change in front of it and calls
itself by jumping. Each loop here ends in every way (normally, `break`, `return` from inside,
`continue`, zero iterations, on the first iteration, on the last), carries scalars, structures,
arrays and strings together, changes some variables only on some paths, nests, and keeps values
of earlier iterations alive elsewhere.
-/

/-! State of every kind, some of it changed only on some paths. -/

@[noinline] def mixedState (n : Nat) : Nat × UInt8 × Float × String × Array Nat × Bool := Id.run do
  let mut a := 0
  let mut b : UInt8 := 250
  let mut f : Float := 1
  let mut s := ""
  let mut xs := #[]
  let mut flag := false
  for i in [0:n] do
    if i % 3 == 0 then a := a + i
    else if i % 3 == 1 then b := b + 3
    else f := f * 0.5
    if i % 4 == 2 then s := s.push (Char.ofNat (97 + i % 26))
    if s.length > xs.size then xs := xs.push (a + b.toNat)
    flag := !flag
  return (a, b, f, s, xs, flag)

/-! Every way to leave. -/

@[noinline] def exits (xs : Array Int) (limit : Int) : String × Int × Nat := Id.run do
  let mut sum : Int := 0
  let mut seen := 0
  for x in xs do
    seen := seen + 1
    if x < 0 then continue
    if x == 99 then break
    if x == 100 then return ("early", sum, seen)
    sum := sum + x
    if sum > limit then return ("over", sum - limit, seen)
  return (if seen == xs.size then "end" else "broke", sum, seen)

@[noinline] def firstIter (n : Nat) (p : Nat → Bool) : Option Nat := Id.run do
  for i in [0:n] do
    if p i then return some i
  return none

/-! Nested loops, inner state reset or kept, both loops left at once. -/

@[noinline] def nested (n m : Nat) : Nat × Nat × List (Nat × Nat) := Id.run do
  let mut total := 0
  let mut inner := 0
  let mut found := []
  for i in [0:n] do
    let mut row := 0
    for j in [i:m] do
      if j == i + 5 then break
      if (i * j) % 7 == 6 then continue
      row := row + i * j
      inner := inner + 1
      if row > 60 then return (total + row, inner, (i, j) :: found)
    if row % 2 == 1 then found := (i, row) :: found
    total := total + row
  return (total, inner, found)

@[noinline] def triangle (n : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do
    for j in [0:i] do
      for k in [0:j] do
        if (i + j + k) % 5 == 0 then c := c + 1
  return c

/-! `while` with conditions on the state, values swapped between variables, ranges with steps, and
several collections at once. -/

@[noinline] def collatz (n : Nat) : Nat × Nat := Id.run do
  let mut x := n
  let mut steps := 0
  let mut top := n
  while x != 1 && steps < 1000 do
    x := if x % 2 == 0 then x / 2 else 3 * x + 1
    if x > top then top := x
    steps := steps + 1
  return (steps, top)
@[noinline] def gcdLoop (a b : UInt64) : UInt64 × Nat := Id.run do
  let mut (x, y) := (a, b)
  let mut n := 0
  while y != 0 do
    (x, y) := (y, x % y)
    n := n + 1
  return (x, n)
@[noinline] def fibSwap (n : Nat) : Nat × Nat := Id.run do
  let mut (a, b) := (0, 1)
  for _ in [0:n] do (a, b) := (b, a + b)
  return (a, b)
@[noinline] def stepped (n : Nat) : List Nat := Id.run do
  let mut out := []
  for i in [n:3 * n + 2:3] do out := i :: out
  for i in [0:n:5], c in "abc".toList, x in #[10, 20, 30, 40] do out := (i * 100 + c.toNat + x) :: out
  return out

/-! Values from earlier iterations kept alive: the state must be copied where it is held. -/

structure St where
  xs : Array Nat
  best : Option (Nat × Nat)
  log : List (Array Nat)
  k : UInt32
  deriving Repr
@[noinline] def held (n : Nat) : St := Id.run do
  let mut s : St := { xs := #[0], best := none, log := [], k := 0 }
  for i in [0:n] do
    let old := s
    s := { s with xs := s.xs.push (i * i), k := s.k + i.toUInt32 }
    if i % 2 == 0 then s := { s with log := old.xs :: s.log }
    match s.best with
    | some (_, v) => if i * i % 11 > v then s := { s with best := some (i, i * i % 11) }
    | none => s := { s with best := some (i, 0) }
    if old.xs.size + 1 != s.xs.size then s := { s with k := 0 }
  return s

/-! Loops that a compiler may split or unroll: bounds and comparisons at the limits of a word, and
invariant values read in every iteration. -/

@[noinline] def bounded (lo hi : UInt64) (k : UInt64) : UInt64 := Id.run do
  let mut i := lo
  let mut h : UInt64 := 0
  while i < hi do
    h := h * 31 + (i ^^^ k)
    i := i + k
    if i < lo then return h + 1000
  return h
@[noinline] def invariant (xs : Array Nat) (d m : Nat) (f : Float) : Nat × Float := Id.run do
  let mut acc := 0
  let mut g := 0.0
  for i in [0:xs.size + 2] do
    acc := (acc + xs.getD i d / d + xs.getD i 0 % m + (2^64 / m)) % 1000003
    g := g + f / m.toFloat + xs.size.toFloat
  return (acc, g)
@[noinline] def down (n : Nat) : List Nat := Id.run do
  let mut i := n
  let mut out := []
  while i > 0 do
    i := i - 1
    if i % 3 == 1 then continue
    out := i :: out
    if i == 4 then break
  return out

def main : IO Unit := do
  for n in [0, 1, 2, 3, 10, 50] do
    IO.println s!"{mixedState n} {repr (held n)}"
    IO.println s!"{nested n (n + 7)} {triangle n} {collatz (n + 1)} {fibSwap n} {stepped n} {down n}"
  for xs in [#[], #[1, 2, 3], #[5, -1, 99, 7], #[-1, -2], #[1, 100, 4], #[40, 50, 60], #[99], #[100]] do
    IO.println s!"{exits xs 80} {exits xs 0} {invariant (xs.map Int.toNat) 3 7 0.5}"
  IO.println s!"{firstIter 0 (fun _ => true)} {firstIter 5 (· == 0)} {firstIter 5 (· == 4)} {firstIter 5 (· == 5)}"
  IO.println s!"{gcdLoop 1071 462} {gcdLoop 0 5} {gcdLoop 5 0} {gcdLoop 0xffffffffffffffff 0x8000000000000000}"
  let top : UInt64 := 0 - 1
  IO.println s!"{bounded 0 0 1} {bounded 0 10 1} {bounded (top - 5) top 4} {bounded (top - 5) top 1} {bounded (top - 5) top 7}"
  IO.println s!"{collatz 27} {collatz 97} {(mixedState 1000).1} {nested 100 200}"

#eval main
