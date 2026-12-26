/-! spec 015 FR115: whether a number leaves another one by a literal is asked without the remainder. Each question here is asked of numbers
around every multiple that matters, of big ones and of ones that aren't, interpreted, compiled just in time and in a program. -/

/-- Around the powers of two, and around the first and the last multiples of `d`. -/
def around (d top : Nat) : List Nat :=
  let powers := (List.range 65).flatMap fun k => [2 ^ k - 2, 2 ^ k - 1, 2 ^ k, 2 ^ k + 1]
  let multiples := [0, d, 2 * d, top / d * d, top / d * d / 2].flatMap fun m => [m - 1, m, m + 1, m + 2]
  (powers ++ multiples ++ List.range 40).filter (· ≤ top)

def summed (xs : List Bool) : Nat := xs.foldl (fun n b => (2 * n + b.toNat) % 1000000007) 1

section words
@[noinline] def by3 (x : UInt32) : Bool := x % 3 == 0
@[noinline] def by10 (x : UInt32) : Bool := x % 10 = 7
@[noinline] def by96 (x : UInt32) : Bool := 95 == x % 96
@[noinline] def byMost (x : UInt32) : Bool := x % 4294967295 == 0
@[noinline] def by255 (x : UInt8) : Bool := x % 255 == 1
@[noinline] def by6 (x : UInt8) : Bool := x % 6 != 5
@[noinline] def by1000 (x : UInt16) : Bool := x % 1000 == 999
@[noinline] def by7 (x : UInt64) : Bool := x % 7 == 0
@[noinline] def byLarge (x : UInt64) : Bool := x % 4000000000000000000 == 1
@[noinline] def byHuge (x : UInt64) : Bool := x % 9223372036854775809 == 2
@[noinline] def bySize (x : USize) : Bool := x % 100 == 1
-- (no question that has other code: a power of two, 1, 0, a number that nothing leaves)
@[noinline] def by8 (x : UInt32) : Bool := x % 8 == 3
@[noinline] def by1 (x : UInt32) : Bool := x % 1 == 0
@[noinline] def by0 (x : UInt32) : Bool := x % 0 == 5
@[noinline] def never (x : UInt32) : Bool := x % 3 == 3
end words

section with_a_sign
@[noinline] def int8By3 (x : Int8) : Bool := x % 3 == 0
@[noinline] def int32By10 (x : Int32) : Bool := x % 10 == -7
@[noinline] def intBy3 (x : Int) : Bool := x % 3 == 0
@[noinline] def intTBy3 (x : Int) : Bool := x.tmod 3 == -1
end with_a_sign

section natural_numbers
@[noinline] def natBy3 (n : Nat) : Bool := n % 3 == 0
@[noinline] def natBy15 (n : Nat) : Bool := 14 = n % 15
@[noinline] def natByLarge (n : Nat) : Bool := n % 1000000000000000000 == 1
@[noinline] def natByObject (n : Nat) : Bool := n % 36893488147419103232 == 1
@[noinline] def natByOne (n : Nat) : Bool := n % 1 == 0
@[noinline] def natByZero (n : Nat) : Bool := n % 0 == 4
end natural_numbers

/-- The remainder is read again, by what holds and by what doesn't. -/
@[noinline] def readTwice (n : Nat) (x : UInt32) : Nat :=
  let r := n % 7
  let s := x % 9
  if r == 3 then r + 100 else if s == 4 then s.toNat + 200 else r * 10 + s.toNat

/-- In one way only, and past a join point. -/
@[noinline] def laterOn (n : Nat) (b : Bool) : String :=
  let r := n % 11
  let s := if b then "yes" else "no"
  if s.length == 3 && r == 0 then s ++ "!" else s

@[noinline] def fizz (n : Nat) : String :=
  if n % 15 == 0 then "FizzBuzz" else if n % 5 == 0 then "Buzz" else if n % 3 == 0 then "Fizz" else toString n

/-- In a loop, whose number is known to be small, and counts what it's asked of. -/
@[noinline] def loop (n : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do
    if i % 6 == 1 then c := c + i
    if i % 100 = 99 then c := c + 1
  return c

/-- The number is somebody's object, and stays theirs. -/
@[noinline] def kept (n : Nat) : Nat × Bool × Nat := (n, n % 12 == 5, n + 1)

@[noinline] def monadic (xs : Array Nat) : StateM Nat Unit := do
  for x in xs do
    if x % 9 == 2 then modify (· + x)

@[noinline] def compacted (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0

def main : IO Unit := do
  let of (d : Nat) (p : UInt32 → Bool) := summed ((around d 4294967295).map fun n => p n.toUInt32)
  IO.println s!"{of 3 by3} {of 10 by10} {of 96 by96} {of 4294967295 byMost} {of 8 by8} {of 1 by1} {of 7 by0} {of 3 never}"
  IO.println s!"{summed ((List.range 256).map fun n => by255 n.toUInt8)} {summed ((List.range 256).map fun n => by6 n.toUInt8)}"
  IO.println s!"{summed ((around 1000 65535).map fun n => by1000 n.toUInt16)}"
  let of (d : Nat) (p : UInt64 → Bool) := summed ((around d 18446744073709551615).map fun n => p n.toUInt64)
  IO.println s!"{of 7 by7} {of 4000000000000000000 byLarge} {of 9223372036854775809 byHuge} {of 100 fun n => bySize n.toUSize}"
  IO.println s!"{summed ((List.range 256).map fun n => int8By3 n.toUInt8.toInt8)}"
  IO.println s!"{of 10 fun n => int32By10 n.toUInt32.toInt32}"
  let ints : List Int := (around 3 18446744073709551616).flatMap fun (n : Nat) => [Int.ofNat n, -Int.ofNat n]
  IO.println s!"{summed (ints.map intBy3)} {summed (ints.map intTBy3)}"
  let nats (d : Nat) := around d (d * 2 ^ 70)
  IO.println s!"{summed ((nats 3).map natBy3)} {summed ((nats 15).map natBy15)} {summed ((nats (10 ^ 18)).map natByLarge)}"
  IO.println s!"{summed ((nats (2 ^ 65)).map natByObject)} {summed ((nats 1).map natByOne)} {summed ((nats 4).map natByZero)}"
  let twice := (nats 63).map fun n => readTwice n n.toUInt32
  IO.println s!"{twice.foldl (fun h x => (h * 31 + x) % 1000000007) 7}"
  IO.println s!"{((nats 11).map fun n => laterOn n (n % 2 == 0)).foldl (· ++ ·) "" |>.hash}"
  IO.println (String.intercalate " " ((List.range 31).map fizz ++ [fizz (15 * 2 ^ 80), fizz (5 * 2 ^ 80), fizz (3 * 2 ^ 80), fizz (2 ^ 80)]))
  IO.println s!"{loop 100000} {kept 17} {kept (12 * 2 ^ 70 + 5)} {kept (2 ^ 70)}"
  IO.println s!"{((monadic ((nats 9).toArray.push 11)).run 0).2}"
  IO.println s!"{compacted ((around 3 4294967295).map (·.toUInt32)).toArray}"

#eval main
