/-!
Loops that run inside their callers (spec 046 FR15), and what a caller does with the `Bool` that one gives: it goes on from each of the
loop's ways out by itself, asks later, keeps the answer, or hands it on. And large alternatives that end in one more turn of the
function's own loop, which have a version for small numbers (spec 015 FR46), with bounds on both sides of 2^63 - 1, the largest number that
isn't an object, and with small numbers that are objects.
-/

def m := 2 ^ 63 - 1

/-- Three ways to no, one to yes. -/
def safe (c d : UInt32) : List UInt32 → Bool
  | [] => true
  | q :: qs => q != c && q + d != c && q != c + d && safe c (d + 1) qs
def place (n : UInt32) : Nat → List UInt32 → UInt64
  | 0, _ => 1
  | rows + 1, qs => n.toNat.fold (fun c _ acc => if safe c.toUInt32 1 qs then acc + place n rows (c.toUInt32 :: qs) else acc) 0

def has (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else has x ys
/-- One way out gives what a comparison says. -/
def last (x : Nat) : List Nat → Bool
  | [] => false
  | [y] => x < y
  | y :: ys => if y = x then true else last x ys
/-- The answer is an object, found or not. -/
def after (x : Nat) (other : String) : List (Nat × String) → String
  | [] => other
  | (y, s) :: ys => if x = y then s else after x other ys

/-- A body behind `i < n` that's too large for two versions; a search in it decides, and what comes then needs `i`, `n` and `n - i` again. -/
@[noinline] def fromTo (i n s : Nat) (xs : List Nat) (l : List Nat) : Nat → Nat × List Nat
  | 0 => (s, l)
  | fuel + 1 =>
    if i < n then
      let k := n - i
      if has (i % 7) xs then fromTo (i + 1) n (s + k * 2 + i % 10 + n / 3) xs (i :: k :: l) fuel
      else fromTo (i + 1) n (s + k + i / 3 + (n - 1) % 1000) xs (n :: l) fuel
    else (s + i, l)
@[noinline] def upTo (i n s : Nat) (xs : List Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 =>
    if i ≤ n then
      let a := i + 1; let b := n - i; let c := i * 2 + n % 13
      let s := if !has (b % 5) xs then s + a + b + c else if has (c % 5) xs then s + a * 2 + b / 7 else s + c + i % 100 + n % 100
      upTo a n (s + a % 3 + (i + 1) / 2) xs fuel
    else s + i + n
@[noinline] def downTo (i n s : Nat) (xs : List Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 =>
    if n < i then
      let j := i - 1
      if last (j % 9) xs then downTo j n (s + i + j + n % 17 + (i - n) * 3 + (i + n) % 11) xs fuel
      else if has (j % 4) xs && has (i % 5) xs then downTo j n (s * 2 + i % 1000 + n % 1000 + (i - n)) xs fuel
      else downTo j n (s + 1) xs fuel
    else s + n
/-- Behind `i ≤ n` there's room for no more than `i`; behind `i < n` for one more, behind `i + 3 ≤ n` for three. Each alternative has more
than the 30 instructions that one may have which isn't a loop's, and fewer than a loop's 60. -/
@[noinline] def upToSmall (i n s : Nat) (xs : List Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 =>
    if i ≤ n then
      if has (i % 5) xs then upToSmall (i + 1) n (s + (n - i) + i % 10) xs fuel
      else upToSmall (i + 1) n (s + i / 3) xs fuel
    else s + i
@[noinline] def belowSmall (i n s : Nat) (xs : List Nat) : Nat → Nat × Nat
  | 0 => (s, i)
  | fuel + 1 =>
    if i < n then
      if has (n % 6) xs then belowSmall (i + 2) n (s + (i + 1) % 9) xs fuel
      else belowSmall (i + 1) n (s + (i + 2) / 3) xs fuel
    else (s + n, i)
@[noinline] def threes (i n s : Nat) (xs : List Nat) : Nat → Nat × Nat
  | 0 => (s, i)
  | fuel + 1 =>
    if i + 3 ≤ n then
      if has (i % 4) xs then threes (i + 3) n (s + (i + 4) / 4) xs fuel
      else threes (i + 1) n (s + (i + 3) + n % 11) xs fuel
    else (s + i, n)
/-- The answer is kept, asked for twice, or given back. -/
@[noinline] def kept (x y : Nat) (xs : List Nat) : Bool × Nat × Bool :=
  let a := has x xs; let n := x + y; let b := last y xs
  (a, if a then n else if b then n * 2 else y, a && b)
@[noinline] def handed (x : Nat) (xs : List Nat) : Bool := if x < m then has x xs else last x xs
@[noinline] def strings (x : Nat) (n : Nat) : List String :=
  let t := [(1, s!"one {n}"), (m, s!"most {n}"), (m + 1, s!"more {n}"), (3, s!"three {n}")]
  let other := s!"none {n}"
  [after x other t, after (x + 1) other t, if after x other t == other then "-" else "found"]
/-- A search inside a search. -/
def both (xs ys : List Nat) : Bool :=
  match xs with
  | [] => false
  | x :: xs => if has x ys then true else both xs ys
@[noinline] def matrix (rows : List (List Nat)) (ys : List Nat) : Nat := rows.foldl (fun s r => if both r ys then s * 2 + 1 else s + 3) 0

def numbers : List Nat := [0, 1, 2, 3, 5, 12, 2 ^ 31, 2 ^ 32 + 1, 2 ^ 62, m - 4, m - 3, m - 1, m, m + 1, m + 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 3, 2 ^ 130]
def lists : List (List Nat) := [[], [0], [3, 1, 4], [5, 2, 6, 0], [m, 1, m + 1, 8], [2 ^ 64, 2, 7]]

def all : IO Unit := do
  for n in [1, 2, 3, 4, 5, 6, 7] do IO.println s!"{place n n.toNat []}"
  for xs in lists do
    let mut h : UInt64 := 7
    for i in numbers do
      for n in numbers do
        h := mixHash h (hash (toString (fromTo i n 1 xs [] 6, upTo i n 1 xs 6, downTo i n 1 xs 6, upToSmall i n 1 xs 6, belowSmall i n 1 xs 6, threes i n 1 xs 6, kept i n xs, handed i xs, strings i n)))
    IO.println s!"{h} {fromTo (m - 2) (m + 2) 0 xs [] 9} {upTo (m - 2) m 0 xs 9} {downTo (m + 2) (m - 2) 0 xs 9} {kept m 3 xs} {handed m xs}"
    IO.println s!"{upToSmall (m - 2) m 0 xs 9} {belowSmall (m - 3) (m + 1) 0 xs 9} {threes (m - 8) m 0 xs 9} {threes (m - 4) (m + 1) 0 xs 9}"
    IO.println s!"{matrix lists xs} {matrix (lists.map (xs ++ ·)) [m, 6]}"

/-- An `Int` past 32 bits is an object, small as it is. -/
@[noinline] unsafe def object (n : Int) : Nat := unsafeCast n

unsafe def objects : IO Unit := do
  let i := object 5000000000; let n := object 5000000004; let l := 5000000007
  for xs in [[1, 2, 3], [i], [5000000000, 4], [n, i, 3]] do
    for (x, y) in [(i, n), (i, l), (3, i), (l, i), (i, i), (n, 2 ^ 64)] do
      IO.println s!"{fromTo x y 1 xs [] 5} {upTo x y 1 xs 5} {downTo y x 1 xs 5} {upToSmall x y 1 xs 5} {belowSmall x y 1 xs 5} {threes x y 1 xs 5} {kept x y xs} {handed x xs}"

unsafe def main : IO Unit := do all; objects

#eval main
