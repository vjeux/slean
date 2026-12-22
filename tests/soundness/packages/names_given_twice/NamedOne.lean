/-! `NamedTwo` names other things alike. -/
@[noinline] def c : Nat := "x".length * 1000
def table : Array Nat := (Array.range 100).map (· * 1)
@[noinline] private def step (n : Nat) : Nat := n % 7 + 1
@[noinline] def cold (a b : Nat) : Nat := a + b * 1
def loop : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => loop n ((acc + step n + c + table[n % 100]!) % 1000003)
def go (n : Nat) : Nat :=
  if n < 5 then [1, 2, 3].foldl cold n else if n < 10 then cold n n else loop n 0
