/-!
What compiled code does after it has compared two natural numbers (spec 015 FR46, spec 047 FR17): behind the test that both
are small it leaves tests and counts out, behind a comparison that one of them isn't it leaves none out. Loops whose bounds
are on both sides of 2^63 - 1, the largest number that isn't an object, and of 2^64; a number that has room for one more, and
one that has none; a number that a join point gets from two sides; the default alternative; and numbers that are objects though
they are small, which `unsafeCast` makes of an `Int` past 32 bits. Each function by itself, with every pair of 26 numbers.
-/

def m := 2 ^ 63 - 1

@[noinline] def sumTo (a : Array Nat) (i n s : Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 => if i < n then sumTo a (i + 1) n (s + a[i]!) fuel else s + i
@[noinline] def setTo (a : Array Nat) (i n : Nat) : Nat → Array Nat
  | 0 => a
  | fuel + 1 => if i < n then setTo (a.set! i (i + n)) (i + 1) n fuel else a.push i
@[noinline] def upTo (i n s : Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 => if i ≤ n then upTo (i + 1) n (s + i * 2) fuel else s + i
@[noinline] def downTo (i n s : Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 => if n < i then downTo (i - 1) n (s + i) fuel else s + i
@[noinline] def until' (i n s : Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 => if i = n then s + i + 1 else until' (i + 1) n (s + i) fuel
/-- `i + 1` has room after `i < n` and none after `i ≤ n`, or `i = n`. -/
@[noinline] def next (i n : Nat) : List Nat :=
  [if i < n then i + 1 else n + 1, if i ≤ n then i + 1 else n + 1, if i = n then i + 1 else i + n, if n < i then n + 1 else i + 1,
   if i < n then i + 2 else n + 2, if i + 1 < n then i + 2 else i + 3, if i + 3 ≤ n then i + 4 else n + 5]
/-- The sum in the test is small, or it isn't. -/
@[noinline] def fours (b : ByteArray) (i n s : Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 => if i + 4 ≤ n then fours b (i + 4) n (s + (b.get! i).toNat + (b.get! (i + 3)).toNat + (i + 3) % 1000) fuel else s + i
/-- A join point gets a small number from one side and any from the other. -/
@[noinline] def joined (i n k : Nat) : Nat × Nat :=
  let j := if i < n then i + 1 else if k = 3 then n * n else n
  let l := if j ≤ k then j else k + j
  (j + 1, l + 1)
/-- The default alternative, behind a number that is or isn't one of a few. -/
@[noinline] def among (i n : Nat) : Nat :=
  match i with
  | 0 => n + 1
  | 1 => n + 2
  | 7 => n * 3
  | j => if j < n then j * 2 + 1 else j - n
@[noinline] def three (i j n : Nat) : Nat :=
  if i < n then if j < i then (n - i) + (i - j) + (n - 1) / (i + 1) else j % (i + 1) + n else if n < j then j - n + i else i * j
/-- The numbers are kept, and counted, on both ways. -/
@[noinline] def kept (i n : Nat) (l : List Nat) : List Nat :=
  if i < n then i :: n :: i :: (i + n) :: l else if i = n then i :: l else n :: n :: (i - 1) :: l
@[noinline] def twice (i n : Nat) : Nat × Nat :=
  let a := i + n; let b := i * n
  if a < b then (a + b, i) else (b + i + n, n)

def numbers : List Nat :=
  [0, 1, 2, 3, 5, 7, 12, 13, 100, 2 ^ 31, 2 ^ 32 + 1, 2 ^ 62 - 1, 2 ^ 62, m - 5, m - 4, m - 3, m - 1, m, m + 1, m + 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
   2 ^ 64 + 3, 2 ^ 127, 2 ^ 200 + 7]

def show' [ToString α] (what : String) (f : Nat → Nat → α) : IO Unit := do
  let mut h : UInt64 := 7
  for i in numbers do
    for n in numbers do
      h := mixHash h (hash (toString (f i n)))
  IO.println s!"{what} {h} {f 3 7} {f (m - 1) m} {f m m} {f m (m + 1)} {f (m + 1) m} {f (2 ^ 64) (2 ^ 64 + 3)}"

def all : IO Unit := do
  let a := (List.range 20).toArray; let b : ByteArray := ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 255, 0, 7]⟩
  -- (an index past the end of an array prints a backtrace)
  for i in [0, 3, 13] do
    for n in [i, i + 1, 19, m, m + 1, 2 ^ 64] do IO.println s!"{sumTo a i n m 5} {setTo a i n 5}"
  show' "upTo" fun i n => upTo i n 1 6
  show' "downTo" fun i n => downTo i n 1 6
  show' "until" fun i n => until' i n 1 6
  show' "next" next
  show' "fours" fun i n => fours b i n 0 5
  for k in [0, 3, m, m + 1] do show' s!"joined {k}" fun i n => joined i n k
  show' "among" among
  for j in [0, 4, m, 2 ^ 64] do show' s!"three {j}" fun i n => three i j n
  show' "kept" fun i n => kept i n [i]
  show' "twice" twice

/-- An `Int` past 32 bits is an object, small as it is; so is a sum that comes down to one. -/
@[noinline] unsafe def object (n : Int) : Nat := unsafeCast n

unsafe def objects : IO Unit := do
  let a := (List.range 9).toArray; let b : ByteArray := ⟨#[1, 2, 3, 4, 5]⟩
  let i := object 5000000000; let n := object 5000000002; let l := 5000000004
  for (x, y) in [(i, n), (i, l), (3, i), (i, 3), (l, i), (i, i), (n, 2 ^ 64), (2 ^ 64, n)] do
    IO.println s!"{decide (x < y)} {decide (x ≤ y)} {x == y} {next x y} {upTo x y 1 3} {fours b x y 0 2} {kept x y []} {joined x y 3} {three x y 9}"
  IO.println s!"{sumTo a 3 i 0 4} {setTo a 3 i 4}"

unsafe def main : IO Unit := do all; objects

#eval main
