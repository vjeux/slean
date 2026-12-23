/-- spec 015 FR68: `f` holds a list its caller still uses, in a type of ten constructors, and `upd`
writes the list's first cell where it has the only reference. -/
inductive WideT where
  | c0 (a : List Nat) (n : Nat)
  | c1 (a : List Nat) (n : Nat)
  | c2 (a : List Nat) (n : Nat)
  | c3 (a : List Nat) (n : Nat)
  | c4 (a : List Nat) (n : Nat)
  | c5 (a : List Nat) (n : Nat)
  | c6 (a : List Nat) (n : Nat)
  | c7 (a : List Nat) (n : Nat)
  | c8 (a : List Nat) (n : Nat)
  | c9 (a : List Nat) (n : Nat)
@[noinline] def wideUpd (d : Nat) (a : List Nat) (n : Nat) : List Nat := match d with
  | 0 => match a with
    | [] => []
    | x :: xs => (x + n) :: xs
  | d + 1 => wideUpd d a n
@[noinline] def wideF (x : WideT) : List Nat × Nat := match x with
  | .c0 a n => (a, n + 0)
  | .c1 a n => (a, n + 1)
  | .c2 a n => (a, n + 2)
  | .c3 a n => (a, n + 3)
  | .c4 a n => (a, n + 4)
  | .c5 a n => (a, n + 5)
  | .c6 a n => (a, n + 6)
  | .c7 a n => (a, n + 7)
  | .c8 a n => (wideUpd 2 a n, n)
  | .c9 a n => (wideUpd 2 a n, n)
@[noinline] def wideFirst (d : Nat) (p : List Nat) (r : List Nat × Nat) : Nat := match d with
  | 0 => p.headD 0 + r.1.length + r.2
  | d + 1 => wideFirst d p r
@[noinline] def chkWide (k : Nat) : Bool :=
  let p := [k, k + 1]
  let r := wideF (WideT.c8 p 100)
  wideFirst 2 p r == k + 102
