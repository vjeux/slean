structure P3 where
  a : Nat
  b : Nat
  c : Nat

/-- Two of the three fields are read in the loop, which builds pairs and returns the structure. -/

@[noinline] def loopWhole (p : P3) (n : Nat) (acc : List (Nat × Nat)) : P3 × List (Nat × Nat) :=
  match n with
  | 0 => (p, acc)
  | n+1 => loopWhole p n ((p.a + n, p.b) :: acc)

@[noinline] def many (k : Nat) : List (P3 × List (Nat × Nat)) :=
  (List.range k).map fun i => loopWhole ⟨i, i + 1, 42⟩ 2 []

def chkLost (k : Nat) : Bool := (many k).all fun (p, _) => p.c == 42
