/-!
Functions without a boxed version of their own, since the file has another function of that name (spec 015 FR10). Once
they have run often they are compiled, and called through their own code: only where that takes its arguments as the
interpreter passes them. `g` has 17 parameters, which a closure's code takes as one array and `g`'s own code one by one.
`h` has a `void` parameter before two others, which compiled code doesn't have at all. (No program: the C that stock
Lean writes for a call of `g._boxed` by its name doesn't compile.)
-/

@[noinline] def g (a b c d e f h i j k l m n o p q r : List Nat) : List Nat :=
  (a ++ b ++ c ++ d ++ e ++ f ++ h ++ i ++ j ++ k ++ l ++ m ++ n ++ o ++ p ++ q ++ r).reverse
@[noinline] def g._boxed (a b c d e f h i j k l m n o p q r : List Nat) : List Nat :=
  a ++ r ++ b ++ c ++ d ++ e ++ f ++ h ++ i ++ j ++ k ++ l ++ m ++ n ++ o ++ p ++ q

def often (n : Nat) : Nat := Id.run do
  let mut s := 0
  for x in [0:n] do
    let r := g [x] [1] [2] [3] [4] [5] [6] [7] [8] [9] [10] [11] [12] [13] [14] [15] [16, x]
    s := s + r.headD 7 + r.length
  return s
#eval often 10
#eval often 5000
#eval g [1] [2] [3] [4] [5] [6] [7] [8] [9] [10] [11] [12] [13] [14] [15] [16] [17]
#eval ([[17]].map (g [1] [2] [3] [4] [5] [6] [7] [8] [9] [10] [11] [12] [13] [14] [15] [16])).map (·.take 3)

@[noinline] def act (a : List Nat) : BaseIO (List Nat) := do
  let r ← IO.mkRef a
  r.modify (0 :: ·)
  r.get

@[noinline] def h (a : List Nat) (w : Void IO.RealWorld) (b c : List Nat) : List Nat :=
  match act a w with
  | ⟨v, _⟩ => (v ++ b ++ c).reverse
@[noinline] def h._boxed (a : List Nat) (w : Void IO.RealWorld) (b c : List Nat) : List Nat :=
  match act a w with
  | ⟨v, _⟩ => v ++ b ++ c

def oftenH (n : Nat) (w : Void IO.RealWorld) : Nat := Id.run do
  let mut s := 0
  for x in [0:n] do
    let r := h [x] w [1] [2, x]
    s := s + r.headD 7 + r.length
  return s
#eval show BaseIO Nat from fun w => ⟨oftenH 10 w, w⟩
#eval show BaseIO Nat from fun w => ⟨oftenH 5000 w, w⟩
#eval show BaseIO (List Nat) from fun w => ⟨h [1] w [2] [3], w⟩
#eval show BaseIO (List (List Nat)) from fun w => ⟨[[3], [4]].map (h [1] w [2]), w⟩

-- A function named as a boxed version is takes the array wherever it's called, by its name too.
@[noinline] def wide._boxed (a b c d e f h i j k l m n o p q r : Nat) : List Nat :=
  [a, b, c, d, e, f, h, i, j, k, l, m, n, o, p, q, r]
@[noinline] def callsWide (a b : Nat) : List Nat :=
  wide._boxed a 2 3 4 5 6 7 8 9 10 11 12 13 14 15 b (a + b)

def oftenWide (n : Nat) : Nat := Id.run do
  let mut s := 0
  for x in [0:n] do
    s := (s * 7 + (callsWide x (s % 5)).foldl (fun t y => (t * 3 + y) % 1000003) 0) % 1000003
  return s
#eval oftenWide 10
#eval oftenWide 5000
#eval callsWide 1 16
