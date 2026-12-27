/-!
Loops on natural numbers, which ask once whether these are small and then go on in a copy of their own for small ones (spec 015 FR119): with
numbers that are small at first and grow past 2^63 - 1, the largest one that isn't an object, in the middle; that are objects from the start
and come back; that a call or a list gives anew on each turn; that are small and an object nonetheless; with loops within loops; and with
`n - k` behind each test that says something of `n`, or nothing.
-/

def m := 2 ^ 63 - 1

/-- From one number to another, a step at a time: past the end of what's small, and back. -/
@[noinline] partial def up (i n step s : Nat) : Nat := if i < n then up (i + step) n step (s + i % 7 + 1) else s * 100 + i % 100
@[noinline] partial def upTo (i n step s : Nat) : Nat := if i ≤ n then upTo (i + step) n step (s + i % 5) else s * 100 + i % 100
@[noinline] partial def down (i n step s : Nat) : Nat := if n < i then down (i - step) n step (s + i % 7 + 1) else s * 100 + i % 100
@[noinline] partial def growing (i s : Nat) : Nat := if i < 2 ^ 70 then growing (i * 3 + 1) (s + i % 11) else s + i % 1000
@[noinline] partial def halves (n s : Nat) : Nat := if n = 0 then s else halves (n / 2) (s + n % 2)
@[noinline] partial def collatz (n : Nat) (s : Nat) : Nat := if n ≤ 1 then s else if n % 2 = 0 then collatz (n / 2) (s + 1) else collatz (3 * n + 1) (s + 1)

/-- `n - k` where the way there says that `n` is at least that much, exactly that much, less, or nothing. -/
def minus1 : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => minus1 n (s + n % 3)
def minus2 : Nat → Nat → Nat
  | 0, s => s
  | 1, s => s + 1
  | n + 2, s => minus2 n (s + n % 3)
@[noinline] partial def atLeast3 (n s : Nat) : Nat := if n < 3 then s * 10 + n else atLeast3 (n - 3) (s + (n - 2) % 4 + (n - 1) % 5 + (n - 4) % 3)
@[noinline] partial def perhaps (n s : Nat) (fuel : Nat) : Nat := if fuel = 0 then s * 10 + n else perhaps (n - 3) (s + (n - 1) % 4) (fuel - 1)
@[noinline] partial def notOne (n s : Nat) : Nat := if n = 1 then s else if n = 0 then s + 1000 else notOne (n - 2) (s + (n - 1) % 9)
@[noinline] partial def below (n k s : Nat) : Nat := if k ≤ n then below (n - k) k (s + (n - k) % 7) else s * 10 + (n - k)

/-- Each turn's number comes from elsewhere: a list, an array, a function that isn't put in, a field that the loop writes. -/
@[noinline] def next (n : Nat) : Nat := if n % 3 = 0 then n + 2 ^ 62 else n / 3
def ofList : List Nat → Nat → Nat
  | [], s => s
  | n :: ns, s => ofList ns (if n < 10 then s + n else s + n % 10 + n / 2 ^ 60)
@[noinline] partial def ofCall (n s fuel : Nat) : Nat := if fuel = 0 then s else ofCall (next n) (s + n % 13) (fuel - 1)
@[noinline] partial def ofArray (xs : Array Nat) (i s : Nat) : Nat := if h : i < xs.size then ofArray xs (i + 1) (s + xs[i] % 17 + (xs[i] - 1) % 5) else s
@[noinline] partial def ofPair (p : Nat × Nat) (fuel : Nat) : Nat × Nat := if fuel = 0 then p else ofPair (p.2 + 1, p.1 * 2) (fuel - 1)

/-- Loops within loops, whose bounds are the outer one's numbers, and one after the other. -/
@[noinline] def within (n k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    for j in [i:n] do
      if j % 2 = 0 then s := s + (j - i) * k else s := s + k
    for j in [0:i:3] do s := s + (n - j) % 5
  return s
@[noinline] def ranges (first behind : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for i in [first:behind] do a := a.push (i % 1000)
  for i in [first:behind:3] do a := a.push (behind - i)
  return a
@[noinline] def both (a b : Nat) : Nat := Id.run do
  let mut (x, y, t) := (a, b, 0)
  while y != 0 do (x, y, t) := (y, x % y, t + 1)
  return x * 1000 + t
@[noinline] def search (xs : Array Nat) (x : Nat) : Nat := Id.run do
  let mut (lo, hi) := (0, xs.size)
  while lo < hi do
    let mid := (lo + hi) / 2
    if xs[mid]! < x then lo := mid + 1 else hi := mid
  return lo

/-- A small number that is an object nonetheless: an `Int` past 32 bits, taken for the natural number that it is. -/
@[noinline] unsafe def asNat (i : Int) : Nat := unsafeCast i
@[implemented_by asNat] def small (i : Int) : Nat := i.toNat
/-- A number that is given back changed, or as it was, by a loop that keeps it. -/
@[noinline] partial def kept (n : Nat) (xs : List Nat) (fuel : Nat) : List Nat := if fuel = 0 then xs else if n % 2 = 0 then kept (n + 1) (n :: xs) (fuel - 1) else kept n (n :: xs) (fuel - 1)

def main : IO Unit := do
  for (i, n) in [(0, 9), (5, 5), (9, 4), (m - 4, m), (m - 4, m + 1), (m - 4, m + 5), (m, m + 3), (m + 1, m + 4), (2 ^ 64 - 3, 2 ^ 64 + 4), (2 ^ 80, 2 ^ 80 + 5)] do
    IO.println [up i n 1 0, up i n 3 0, upTo i n 1 0, upTo i n 4 0, down n i 1 0, down n i 3 0, down (n + 2) i 2 0]
  IO.println [growing 0 0, growing 5 1, growing (m - 1) 0, growing (2 ^ 71) 0]
  for n in [0, 1, 2, 3, 7, 1000, m - 1, m, m + 1, 2 ^ 64 - 1, 2 ^ 64, 3 ^ 50, 7 ^ 45] do
    IO.println [halves n 0, if n < 10000 then collatz n 0 else collatz (n % 10007) 0, both n 12, both 1071 n, both n (n / 3 + 1), ofCall n 0 40, ofCall (n + 2) 0 9]
  IO.println [minus1 10 0, minus2 10 0, minus2 11 0, atLeast3 20 0, atLeast3 2 0, perhaps 7 0 5, perhaps 20 0 5, notOne 9 0, notOne 8 0, notOne 0 0]
  IO.println [perhaps (m + 5) 0 4, perhaps (m + 1) 0 4, perhaps (2 ^ 64 + 1) 0 9, below 100 7 0, below (m + 9) (2 ^ 62) 0, below 5 9 0, below (2 ^ 65) (m / 2) 0]
  IO.println (ofList [1, 9, 10, m, m + 1, 2 ^ 64, 0, 5] 0)
  IO.println (ofArray #[0, 1, m, m + 1, 2 ^ 64, 5, 2 ^ 90, 0] 0 0)
  IO.println [ofPair (1, 2) 10, ofPair (m - 3, 5) 10, ofPair (0, m) 130]
  IO.println [within 0 1, within 1 5, within 9 3, within 14 (2 ^ 62), within 6 (m + 1)]
  IO.println [ranges 0 10, ranges 5 5, ranges (m - 3) (m + 4), ranges (2 ^ 64 - 1) (2 ^ 64 + 3)]
  let xs := #[1, 5, 5, 9, 1000, m, m + 1, 2 ^ 64]
  IO.println ([0, 1, 2, 5, 6, 10, m - 1, m, m + 1, m + 2, 2 ^ 64, 2 ^ 65].map (search xs))
  let odd := [(5000000000 : Int), 3, 2 ^ 40, 4294967295].map small
  for n in odd do IO.println [up n (n + 5) 1 0, down (n + 5) n 2 0, halves n 0, notOne (n % 50 + n - n) 0, atLeast3 (n - (n - 11)) 0, up 0 (n / n + 3) 1 0]
  IO.println [kept 4 [] 3, kept (m - 1) [] 4, kept (m + 1) [] 3, kept (small 5000000000) [] 3]

#eval main
